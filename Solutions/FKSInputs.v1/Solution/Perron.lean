/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Zeros

/-!
# A positive majorant from the signed explicit formula

Use the smaller height `U` *before* taking norms. Pair the absolute contributions,
not the signed terms, and only then change the cutoff to the open interval `(0,T)`.
-/

namespace FKSInputs.v1
open Real IEANTN
open scoped ComplexConjugate

/-- Both signs of the ordinate, including the endpoints but not the trivial zeros. -/
def ordinates (U : ℝ) : Set ℝ := {t | t ≠ 0 ∧ |t| ≤ U}

/-- Cully-Hugill and Johnston, arXiv:2111.10001v5, Theorem 1.2 (1.5), first row
of Table 4 (`α = 1/2`, `λ = 0.48`). As in §1.1, `ψ` counts `n ≤ x` even at prime
powers. The residue at a zero of order `m` contributes `-m x^ρ/ρ`. -/
def signedFormula : Prop :=
  ∀ x U : ℝ, exp 40 < x → max 51 (log x) < U → U < (√x - 2) / 2 →
    ‖(↑(Chebyshev.psi x - x) : ℂ) +
      zetaZeroesSum Set.univ (ordinates U) (fun z ↦ (x : ℂ) ^ z / z)‖ ≤
        6.431 * x * log x / U

private lemma pair {U : ℝ} (hf : (zetaZeroesIn Set.univ (ordinates U)).Finite)
    (f : ℂ → ℝ) (hsym : ∀ z : ℂ, z.im ≠ 0 → f (conj z) = f z) :
    ∑ z ∈ hf.toFinset, f z = 2 * ∑ z ∈ hf.toFinset with 0 < z.im, f z := by
  have hmem {z : ℂ} (hz : z ∈ hf.toFinset) : conj z ∈ hf.toFinset := by
    obtain ⟨_, ⟨hne, hle⟩, hzeta⟩ := hf.mem_toFinset.mp hz
    apply hf.mem_toFinset.mpr
    refine ⟨trivial, ⟨by simpa using hne, by simpa using hle⟩, ?_⟩
    change riemannZeta (conj z) = 0
    rw [riemannZeta_conj, show riemannZeta z = 0 from hzeta, map_zero]
  rw [← Finset.sum_filter_add_sum_filter_not hf.toFinset (fun z ↦ 0 < z.im) f, two_mul]
  congr 1
  refine Finset.sum_bij' (fun z _ ↦ conj z) (fun z _ ↦ conj z) ?_ ?_
    (fun _ _ ↦ Complex.conj_conj _) (fun _ _ ↦ Complex.conj_conj _) ?_
  · intro z hz
    obtain ⟨hz, h⟩ := Finset.mem_filter.mp hz
    have hn := (hf.mem_toFinset.mp hz).2.1.1
    exact Finset.mem_filter.mpr ⟨hmem hz, by rw [Complex.conj_im]; grind⟩
  · intro z hz
    obtain ⟨hz, h⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hmem hz, by rw [Complex.conj_im]; linarith⟩
  · exact fun z hz ↦ (hsym z (hf.mem_toFinset.mp (Finset.mem_filter.mp hz).1).2.1.1).symm

private lemma norm_term {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖(x : ℂ) ^ z / z * zetaOrder z‖ / x =
      exp (log x * (z.re - 1)) / ‖z‖ * |(zetaOrder z : ℝ)| := by
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_intCast,
    Real.rpow_def_of_pos hx, mul_sub, mul_one, Real.exp_sub, Real.exp_log hx]
  ring

/-- The closed, two-sided signed sum is bounded after normalization by twice
an open sum of positive terms. Both `tsum`s reduce to genuine finite sums. -/
lemma signed_sum_le {x U T : ℝ} (hx : 0 < x) (hUT : U < T) :
    ‖zetaZeroesSum Set.univ (ordinates U) (fun z ↦ (x : ℂ) ^ z / z)‖ / x ≤
      2 * zetaZeroesSum Set.univ (Set.Ioo 0 T)
        (fun z ↦ exp (log x * (z.re - 1)) / z.im) := by
  have hu := finite_zeros (J := ordinates U) (T := U) fun _ ht ↦ ht
  have ht := finite_zeros (J := Set.Ioo 0 T) (T := T)
    fun _ h ↦ ⟨h.1.ne', by rw [abs_of_pos h.1]; exact h.2.le⟩
  rw [sum_eq hu, sum_eq ht]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hx.le).trans ?_
  rw [Finset.sum_div, pair hu]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsub : (hu.toFinset.filter fun z ↦ 0 < z.im) ⊆ ht.toFinset := by
      intro z hz
      obtain ⟨hz, hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, ⟨_, hb⟩, hzeta⟩ := hu.mem_toFinset.mp hz
      exact ht.mem_toFinset.mpr ⟨trivial, ⟨hp, (le_abs_self _).trans_lt (hb.trans_lt hUT)⟩, hzeta⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine Finset.sum_le_sum fun z hz ↦ ?_
      have hp := (Finset.mem_filter.mp hz).2
      rw [norm_term hx, abs_of_nonneg (order_nonneg hp)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (exp_pos _).le hp (Complex.im_le_norm z)) (order_nonneg hp)
    · intro z hz _
      have hp := (ht.mem_toFinset.mp hz).2.1.1
      exact mul_nonneg (div_nonneg (exp_pos _).le hp.le) (order_nonneg hp)
  · intro z hz
    rw [norm_term hx, norm_term hx, Complex.conj_re, Complex.norm_conj, order_conj hz]

private lemma remainder {x T : ℝ} (hx : 0 < x) (hL : 200000 ≤ log x) (hT : 0 < T) :
    6.431 * x * log x / (2 * T / 5) / x ≤ 2 * log x ^ 2 / T := by
  calc
    _ = 16.0775 * log x / T := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hT.le

/-- The reduction uses no density estimate or verified height. -/
theorem perron_of_signedFormula (chj : signedFormula) : perron := by
  intro x T hx hlo hhi
  have hx0 := (exp_pos _).trans_le hx
  have hL : 200000 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have hT : 0 < T := by linarith
  have hs : 4 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith [Real.add_one_le_exp 200000]
  let U := 2 * T / 5
  have hU : max 51 (log x) < U := by unfold U; apply max_lt <;> linarith
  have hU' : U < (√x - 2) / 2 := by unfold U; linarith
  have hUT : U < T := by unfold U; linarith
  have h := chj x U ((exp_lt_exp.mpr (by norm_num : (40 : ℝ) < 200000)).trans_le hx) hU hU'
  let S := zetaZeroesSum Set.univ (ordinates U) (fun z ↦ (x : ℂ) ^ z / z)
  let D : ℂ := ↑(Chebyshev.psi x - x)
  calc
    Eψ x = ‖D + S - S‖ / x := by rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; rfl
    _ ≤ (6.431 * x * log x / U + ‖S‖) / x :=
      div_le_div_of_nonneg_right (norm_sub_le_of_le h le_rfl) hx0.le
    _ ≤ _ := by
      rw [add_div, add_comm]
      exact add_le_add (signed_sum_le hx0 hUT) (remainder hx0 hL hT)

end FKSInputs.v1
