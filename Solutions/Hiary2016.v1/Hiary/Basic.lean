/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Basic helpers for `Hiary2016.v1`

Provides log and harmonic inequalities, telescoping `Icc` sums, Abel partial summation,
`Finset.Icc` floor-to-`ℕ` reindexing, `distToInteger` utilities, exponential-sum identities,
and numerical constant bounds.
-/

namespace Hiary

open Complex Real
open scoped BigOperators

/-! ### Telescoping sum helpers -/

/-- Telescoping sum over `Finset.Icc a b` in `ℕ`: `∑_{k=a}^b (f k - f (k+1)) = f a - f (b+1)`. -/
lemma sum_Icc_sub_succ_nat {M : Type*} [AddCommGroup M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  have hIco : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b + 1 = a + d := ⟨b + 1 - a, by omega⟩
  rw [hd]
  clear hab hd hIco b
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsplit : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : a + d ∉ Finset.Ico a (a + d) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnot, ih, add_comm _ (f a - f (a + d)),
      sub_add_sub_cancel, Nat.add_assoc]

/-- Telescoping sum over `Finset.Icc a b` in `ℤ`: `∑_{k=a}^b (f k - f (k+1)) = f a - f (b+1)`. -/
lemma sum_Icc_sub_succ_int {M : Type*} [AddCommGroup M] (f : ℤ → M) {a b : ℤ}
    (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  have hIco : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b + 1 = a + (d : ℤ) := ⟨(b + 1 - a).toNat, by omega⟩
  rw [hd]
  clear hab hd hIco b
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsplit : Finset.Ico a (a + ((d + 1 : ℕ) : ℤ)) =
        insert (a + (d : ℤ)) (Finset.Ico a (a + (d : ℤ))) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : a + (d : ℤ) ∉ Finset.Ico a (a + (d : ℤ)) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hcast : a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 := by push_cast; ring
    rw [hcast, add_comm _ (f a - f (a + (d : ℤ))), sub_add_sub_cancel]

/-! ### Log and harmonic inequalities -/

/-- For `u ∈ [0, 1)`, `2 * u ≤ log ((1 + u) / (1 - u))`. -/
lemma two_mul_le_log_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let h : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hmono : MonotoneOn h (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : 1 + x ≠ 0 := by linarith [hx.1]
      have h2 : 1 - x ≠ 0 := by linarith [hx.2]
      exact (((Real.continuousAt_log h1).comp (continuousAt_const.add continuousAt_id)).sub
        ((Real.continuousAt_log h2).comp (continuousAt_const.sub continuousAt_id))).sub
        (continuousAt_const.mul continuousAt_id)
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : 1 + x ≠ 0 := by linarith [hx.1, hx.2]
      have h2 : 1 - x ≠ 0 := by linarith [hx.1, hx.2]
      have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1
      have hd2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
        have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        simpa [div_eq_mul_inv] using hsub.log h2
      have hd3 : HasDerivAt (fun y => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : 1 + x ≠ 0 := by linarith [hx.1, hx.2]
      have h2 : 1 - x ≠ 0 := by linarith [hx.1, hx.2]
      have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1
      have hd2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
        have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        simpa [div_eq_mul_inv] using hsub.log h2
      have hd3 : HasDerivAt (fun y => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hd : HasDerivAt h (1 / (1 + x) - -1 / (1 - x) - 2) x := (hd1.sub hd2).sub hd3
      rw [hd.deriv]
      have hpos : 0 < (1 + x) * (1 - x) := by nlinarith [hx.1, hx.2]
      have h_eq : 1 / (1 + x) - -1 / (1 - x) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
        field_simp
        ring
      rw [h_eq]
      exact div_nonneg (by positivity) hpos.le
  have h0 : h 0 = 0 := by simp [h]
  have hu : h 0 ≤ h u := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  dsimp [h] at hu
  linarith

/-- For `u ∈ [0, 1)`, `log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2)`. -/
lemma log_div_le_two_mul_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x))
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : 1 + x ≠ 0 := by linarith [hx.1]
      have h2 : 1 - x ≠ 0 := by linarith [hx.2]
      have h3 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      exact ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) h3).sub
        (((Real.continuousAt_log h1).comp (continuousAt_const.add continuousAt_id)).sub
          ((Real.continuousAt_log h2).comp (continuousAt_const.sub continuousAt_id)))
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : 1 + x ≠ 0 := by linarith [hx.1, hx.2]
      have h2 : 1 - x ≠ 0 := by linarith [hx.1, hx.2]
      have h3 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hd0 : HasDerivAt (fun y => 2 * y / (1 - y ^ 2))
          ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
        have hnum : HasDerivAt (fun y => 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have hden : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_sub 1
        exact hnum.div hden h3
      have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1
      have hd2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
        have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        simpa [div_eq_mul_inv] using hsub.log h2
      exact (hd0.sub (hd1.sub hd2)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 : 1 + x ≠ 0 := by linarith [hx.1, hx.2]
      have h2 : 1 - x ≠ 0 := by linarith [hx.1, hx.2]
      have h3 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hd0 : HasDerivAt (fun y => 2 * y / (1 - y ^ 2))
          ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
        have hnum : HasDerivAt (fun y => 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        have hden : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_sub 1
        exact hnum.div hden h3
      have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1
      have hd2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
        have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        simpa [div_eq_mul_inv] using hsub.log h2
      have hd : HasDerivAt g
          ((2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2 -
            (1 / (1 + x) - -1 / (1 - x))) x := hd0.sub (hd1.sub hd2)
      rw [hd.deriv]
      have h_eq : (2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2 -
          (1 / (1 + x) - -1 / (1 - x)) = 4 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
        have hsq : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
        rw [hsq]
        field_simp
        ring
      rw [h_eq]
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hu : g 0 ≤ g u := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  dsimp [g] at hu
  linarith

/-- Harmonic upper bound `∑_{k=1}^N k⁻¹ ≤ 1 + log (N + 1/2) - log (3/2)` for `1 ≤ N`. -/
lemma harmonic_le_log_add_half {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) ≤ 1 + Real.log ((N : ℝ) + 1 / 2) - Real.log (3 / 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    let u : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by
      dsimp [u]
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤
        Real.log (((m + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((m : ℝ) + 1 / 2) := by
      have hlog := two_mul_le_log_div hu0 hu1
      have h2u : 2 * u = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        dsimp [u]; push_cast; field_simp
      have hquot : (1 + u) / (1 - u) = (((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1 / 2) := by
        rw [div_eq_div_iff (by linarith) (by positivity)]
        dsimp [u]; push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have hdiv : Real.log ((((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1 / 2)) =
          Real.log (((m + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((m : ℝ) + 1 / 2) :=
        Real.log_div (by positivity) (by positivity)
      rw [h2u, hquot, hdiv] at hlog
      exact hlog
    linarith

/-- Harmonic-interval bound over integer floors:
`∑_{n ∈ (a, b]} n⁻¹ ≤ a⁻¹ + log (b / a)` for `0 < a ≤ b`. -/
lemma sum_inv_Icc_floor_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, ((n : ℝ)⁻¹) ≤ a⁻¹ + Real.log (b / a) := by
  by_cases hle : ⌊b⌋ < ⌊a⌋ + 1
  · have hempty : Finset.Icc (⌊a⌋ + 1) ⌊b⌋ = ∅ := Finset.Icc_eq_empty_of_lt hle
    rw [hempty, Finset.sum_empty]
    have hba : 1 ≤ b / a := (one_le_div ha).2 hab
    have hlog : 0 ≤ Real.log (b / a) := Real.log_nonneg hba
    positivity
  · push Not at hle
    let k0 : ℤ := ⌊a⌋ + 1
    let k1 : ℤ := ⌊b⌋
    have hk0_gt : a < (k0 : ℝ) := by
      dsimp [k0]; push_cast; exact Int.lt_floor_add_one a
    have hk1_le : (k1 : ℝ) ≤ b := Int.floor_le b
    have hk0_pos : (0 : ℝ) < (k0 : ℝ) := ha.trans hk0_gt
    have hk0_le_k1 : k0 ≤ k1 := hle
    have hsum_split : ∑ n ∈ Finset.Icc k0 k1, ((n : ℝ)⁻¹) =
        (k0 : ℝ)⁻¹ + ∑ n ∈ Finset.Icc (k0 + 1) k1, ((n : ℝ)⁻¹) := by
      have hIcc : Finset.Icc k0 k1 = insert k0 (Finset.Icc (k0 + 1) k1) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : k0 ∉ Finset.Icc (k0 + 1) k1 := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
    have hstep_sum : ∑ n ∈ Finset.Icc (k0 + 1) k1, ((n : ℝ)⁻¹) ≤
        ∑ n ∈ Finset.Icc (k0 + 1) k1, (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1)) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn1 : k0 + 1 ≤ n := hn.1
      have hn_gt_1 : (1 : ℝ) < (n : ℝ) := by
        have : (k0 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hpos_div : 0 < ((n : ℝ) - 1) / (n : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hpos_div
      have hlog_div : Real.log (((n : ℝ) - 1) / (n : ℝ)) =
          Real.log ((n : ℝ) - 1) - Real.log (n : ℝ) :=
        Real.log_div (by linarith) (by linarith)
      have h_rhs : ((n : ℝ) - 1) / (n : ℝ) - 1 = -((n : ℝ)⁻¹) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp; ring
      rw [hlog_div, h_rhs] at hlog
      linarith
    have htelescope : ∑ n ∈ Finset.Icc (k0 + 1) k1, (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1)) =
        Real.log (k1 : ℝ) - Real.log (k0 : ℝ) := by
      have hsub : ∑ n ∈ Finset.Icc (k0 + 1) k1, (Real.log ((n : ℝ) - 1) - Real.log (n : ℝ)) =
          Real.log (((k0 + 1 : ℤ) : ℝ) - 1) - Real.log (((k1 + 1 : ℤ) : ℝ) - 1) := by
        have h := sum_Icc_sub_succ_int (fun m : ℤ => Real.log ((m : ℝ) - 1))
          (a := k0 + 1) (b := k1) (by omega)
        simpa [Int.cast_add, Int.cast_one, add_sub_cancel_right] using h
      have hneg : ∑ n ∈ Finset.Icc (k0 + 1) k1, (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1)) =
          -(∑ n ∈ Finset.Icc (k0 + 1) k1, (Real.log ((n : ℝ) - 1) - Real.log (n : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hneg, hsub]
      push_cast
      simp only [add_sub_cancel_right]
      ring
    have hk0_inv : (k0 : ℝ)⁻¹ ≤ a⁻¹ := inv_anti₀ ha hk0_gt.le
    have hlog_le : Real.log (k1 : ℝ) - Real.log (k0 : ℝ) ≤ Real.log (b / a) := by
      have hk1_pos : (0 : ℝ) < (k1 : ℝ) := hk0_pos.trans_le (by exact_mod_cast hk0_le_k1)
      have hdiv1 : Real.log (k1 : ℝ) - Real.log (k0 : ℝ) = Real.log ((k1 : ℝ) / (k0 : ℝ)) :=
        (Real.log_div hk1_pos.ne' hk0_pos.ne').symm
      rw [hdiv1]
      refine Real.log_le_log (div_pos hk1_pos hk0_pos) ?_
      exact div_le_div₀ (by linarith) hk1_le ha hk0_gt.le
    linarith

/-- Tangent bound for `Real.log` at `c > 0`: `log x ≤ log c + x / c - 1`. -/
lemma log_le_linear_at {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ Real.log c + x / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

/-! ### `Finset.Icc` floor-to-`ℕ` reindexing and Abel summation -/

/-- Reindex a sum over `Finset.Icc (a : ℤ) (b : ℤ)` to `Finset.Icc a b` (`ℕ`). -/
lemma sum_Icc_int_eq_nat {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℤ → M) :
    (∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), g k) = ∑ k ∈ Finset.Icc a b, g (k : ℤ) := by
  symm
  refine Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    exact Int.ofNat.inj h
  · intro c hc
    rw [Finset.mem_Icc] at hc
    refine ⟨c.toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro k _
    rfl

/-- Reindex a sum over `Finset.Icc (⌊(m : ℝ)⌋ + 1) ⌊(n : ℝ)⌋` (`ℤ`)
to `Finset.Icc (m + 1) n` (`ℕ`). -/
lemma sum_Icc_floor_nat_eq {M : Type*} [AddCommMonoid M] (m n : ℕ) (g : ℤ → M) :
    (∑ k ∈ Finset.Icc (⌊(m : ℝ)⌋ + 1) ⌊(n : ℝ)⌋, g k) =
      ∑ k ∈ Finset.Icc (m + 1) n, g (k : ℤ) := by
  rw [Int.floor_natCast, Int.floor_natCast]
  exact sum_Icc_int_eq_nat (m + 1) n g

/-- Real-argument version of `sum_Icc_floor_nat_eq`. -/
lemma sum_Icc_floor_nat_real {M : Type*} [AddCommMonoid M] (m n : ℕ) (g : ℝ → M) :
    (∑ k ∈ Finset.Icc (⌊(m : ℝ)⌋ + 1) ⌊(n : ℝ)⌋, g (k : ℝ)) =
      ∑ k ∈ Finset.Icc (m + 1) n, g (k : ℝ) := by
  simpa using sum_Icc_floor_nat_eq m n (fun k => g (k : ℝ))

private lemma abel_summation_identity (M L : ℕ) (z : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc (M + 1) (M + L), z n / (n : ℂ) =
      (∑ n ∈ Finset.Icc (M + 1) (M + L), z n) / ((M + L : ℕ) : ℂ) +
        ∑ k ∈ Finset.Icc (M + 1) (M + L - 1),
          (∑ n ∈ Finset.Icc (M + 1) k, z n) * (((k : ℂ)⁻¹) - ((k + 1 : ℕ) : ℂ)⁻¹) := by
  induction L with
  | zero =>
    have h1 : Finset.Icc (M + 1) (M + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have h2 : Finset.Icc (M + 1) (M + 0 - 1) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp
  | succ L ih =>
    by_cases hL : L = 0
    · subst hL
      have h2 : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
        ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [Finset.Icc_self, div_eq_mul_inv]
    · have hIcc1 : Finset.Icc (M + 1) (M + (L + 1)) =
          insert (M + (L + 1)) (Finset.Icc (M + 1) (M + L)) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : M + (L + 1) ∉ Finset.Icc (M + 1) (M + L) := by
        simp only [Finset.mem_Icc]; omega
      have hIcc2 : Finset.Icc (M + 1) (M + (L + 1) - 1) =
          insert (M + L) (Finset.Icc (M + 1) (M + L - 1)) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : M + L ∉ Finset.Icc (M + 1) (M + L - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1,
        hIcc2, Finset.sum_insert hnot2]
      have hcast : ((M + L + 1 : ℕ) : ℂ) = ((M + (L + 1) : ℕ) : ℂ) := by
        push_cast; ring
      rw [hcast]
      simp only [div_eq_mul_inv]
      ring

/-- Abel partial summation upper bound over `Finset.Icc (M + 1) (M + L)` (`ℕ`). -/
lemma abel_summation_inv_bound {M L : ℕ} {z : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k ∈ Finset.Icc (M + 1) (M + L),
      ‖∑ n ∈ Finset.Icc (M + 1) k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), z n / (n : ℂ)‖ ≤ B / ((M + 1 : ℕ) : ℝ) := by
  by_cases hL : L = 0
  · subst hL
    have hempty : Finset.Icc (M + 1) (M + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL
    rw [abel_summation_identity M L z]
    refine (norm_add_le _ _).trans ?_
    have hfirst : ‖(∑ n ∈ Finset.Icc (M + 1) (M + L), z n) / ((M + L : ℕ) : ℂ)‖ ≤
        B / ((M + L : ℕ) : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hS (M + L) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))
        (by positivity)
    have hsecond : ‖∑ k ∈ Finset.Icc (M + 1) (M + L - 1),
          (∑ n ∈ Finset.Icc (M + 1) k, z n) * (((k : ℂ)⁻¹) - ((k + 1 : ℕ) : ℂ)⁻¹)‖ ≤
        ∑ k ∈ Finset.Icc (M + 1) (M + L - 1),
          B * (((k : ℝ)⁻¹) - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_mem : k ∈ Finset.Icc (M + 1) (M + L) := Finset.mem_Icc.2 ⟨hk.1, by omega⟩
      rw [norm_mul]
      have hdiff_cast : ((k : ℂ)⁻¹ - ((k + 1 : ℕ) : ℂ)⁻¹) =
          (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      have hdiff_nonneg : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
        linarith [inv_anti₀ hk_pos hk_le]
      rw [hdiff_cast, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
      exact mul_le_mul_of_nonneg_right (hS k hk_mem) hdiff_nonneg
    have htelescope : ∑ k ∈ Finset.Icc (M + 1) (M + L - 1),
          B * (((k : ℝ)⁻¹) - ((k + 1 : ℕ) : ℝ)⁻¹) =
        B * (((M + 1 : ℕ) : ℝ)⁻¹ - ((M + L : ℕ) : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := sum_Icc_sub_succ_nat (fun k : ℕ => ((k : ℝ)⁻¹))
        (a := M + 1) (b := M + L - 1) (by omega)
      have h1 : M + L - 1 + 1 = M + L := by omega
      rw [h1] at h
      exact h
    have hsum_le : B / ((M + L : ℕ) : ℝ) +
        B * (((M + 1 : ℕ) : ℝ)⁻¹ - ((M + L : ℕ) : ℝ)⁻¹) = B / ((M + 1 : ℕ) : ℝ) := by
      ring
    linarith

/-- Abel partial summation upper bound over `Finset.Icc (⌊a⌋ + 1) ⌊b⌋` (`ℤ`) for `0 < a`. -/
lemma abel_summation_Icc_floor_bound {a b : ℝ} {z : ℤ → ℂ} {B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (hS : ∀ k ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋,
      ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, z n / (n : ℂ)‖ ≤ B / a := by
  by_cases hle : ⌊b⌋ < ⌊a⌋ + 1
  · have hempty : Finset.Icc (⌊a⌋ + 1) ⌊b⌋ = ∅ := Finset.Icc_eq_empty_of_lt hle
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hle
    have hfa_nonneg : 0 ≤ ⌊a⌋ := Int.floor_nonneg.2 ha.le
    let M : ℕ := ⌊a⌋.toNat
    let L : ℕ := (⌊b⌋ - ⌊a⌋).toNat
    have hM : (M : ℤ) = ⌊a⌋ := Int.toNat_of_nonneg hfa_nonneg
    have hML : ((M + L : ℕ) : ℤ) = ⌊b⌋ := by
      dsimp [M, L]; omega
    have hM1 : ((M + 1 : ℕ) : ℤ) = ⌊a⌋ + 1 := by
      push_cast; rw [hM]
    have h_reindex : ∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, z n / (n : ℂ) =
        ∑ n ∈ Finset.Icc (M + 1) (M + L), z (n : ℤ) / (n : ℂ) := by
      rw [← hM1, ← hML]
      simpa using sum_Icc_int_eq_nat (M + 1) (M + L) (fun n => z n / (n : ℂ))
    rw [h_reindex]
    have hS' : ∀ k ∈ Finset.Icc (M + 1) (M + L),
        ‖∑ n ∈ Finset.Icc (M + 1) k, z (n : ℤ)‖ ≤ B := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_mem : (k : ℤ) ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋ := by
        rw [Finset.mem_Icc, ← hM1, ← hML]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have h_eq : ∑ n ∈ Finset.Icc (M + 1) k, z (n : ℤ) =
          ∑ n ∈ Finset.Icc (⌊a⌋ + 1) (k : ℤ), z n := by
        rw [← hM1, sum_Icc_int_eq_nat]
      rw [h_eq]
      exact hS (k : ℤ) hk_mem
    refine (abel_summation_inv_bound hB hS').trans ?_
    have hlt : a < ((M + 1 : ℕ) : ℝ) := by
      have : ((M + 1 : ℕ) : ℝ) = ((⌊a⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast hM1
      rw [this]
      push_cast
      exact Int.lt_floor_add_one a
    exact div_le_div_of_nonneg_left hB ha hlt.le


private lemma abel_summation_weight_identity (M L : ℕ) (z : ℕ → ℂ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc (M + 1) (M + L), z n * (w n : ℂ) =
      (∑ n ∈ Finset.Icc (M + 1) (M + L), z n) * (w (M + L) : ℂ) +
        ∑ k ∈ Finset.Icc (M + 1) (M + L - 1),
          (∑ n ∈ Finset.Icc (M + 1) k, z n) * ((w k : ℂ) - (w (k + 1) : ℂ)) := by
  induction L with
  | zero =>
    have h1 : Finset.Icc (M + 1) (M + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have h2 : Finset.Icc (M + 1) (M + 0 - 1) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp
  | succ L ih =>
    by_cases hL : L = 0
    · subst hL
      have h2 : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
        ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [Finset.Icc_self]
    · have hIcc1 : Finset.Icc (M + 1) (M + (L + 1)) =
          insert (M + (L + 1)) (Finset.Icc (M + 1) (M + L)) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : M + (L + 1) ∉ Finset.Icc (M + 1) (M + L) := by
        simp only [Finset.mem_Icc]; omega
      have hIcc2 : Finset.Icc (M + 1) (M + (L + 1) - 1) =
          insert (M + L) (Finset.Icc (M + 1) (M + L - 1)) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : M + L ∉ Finset.Icc (M + 1) (M + L - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1,
        hIcc2, Finset.sum_insert hnot2, show M + (L + 1) = M + L + 1 by omega]
      ring

/-- Abel partial summation bound for nonneg antitone real weights over `Icc (M + 1) (M + L)`. -/
lemma abel_summation_weight_bound {M L : ℕ} {z : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw_nonneg : ∀ k, M + 1 ≤ k → 0 ≤ w k)
    (hw_anti : ∀ k ∈ Finset.Icc (M + 1) (M + L - 1), w (k + 1) ≤ w k)
    (hS : ∀ k ∈ Finset.Icc (M + 1) (M + L),
      ‖∑ n ∈ Finset.Icc (M + 1) k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), z n * (w n : ℂ)‖ ≤ B * w (M + 1) := by
  by_cases hL : L = 0
  · subst hL
    have hempty : Finset.Icc (M + 1) (M + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hB (hw_nonneg (M + 1) le_rfl)
  · have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL
    rw [abel_summation_weight_identity M L z w]
    refine (norm_add_le _ _).trans ?_
    have hML_nonneg : 0 ≤ w (M + L) := hw_nonneg (M + L) (by omega)
    have hfirst : ‖(∑ n ∈ Finset.Icc (M + 1) (M + L), z n) * (w (M + L) : ℂ)‖ ≤
        B * w (M + L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hML_nonneg]
      exact mul_le_mul_of_nonneg_right
        (hS (M + L) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)) hML_nonneg
    have hsecond : ‖∑ k ∈ Finset.Icc (M + 1) (M + L - 1),
          (∑ n ∈ Finset.Icc (M + 1) k, z n) * ((w k : ℂ) - (w (k + 1) : ℂ))‖ ≤
        ∑ k ∈ Finset.Icc (M + 1) (M + L - 1), B * (w k - w (k + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum ?_
      intro k hk
      have hk_Icc := Finset.mem_Icc.1 hk
      have hk_mem : k ∈ Finset.Icc (M + 1) (M + L) := Finset.mem_Icc.2 ⟨hk_Icc.1, by omega⟩
      have hdiff_nonneg : 0 ≤ w k - w (k + 1) := sub_nonneg.2 (hw_anti k hk)
      have hdiff_cast : ((w k : ℂ) - (w (k + 1) : ℂ)) = (((w k - w (k + 1) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [norm_mul, hdiff_cast, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
      exact mul_le_mul_of_nonneg_right (hS k hk_mem) hdiff_nonneg
    have htelescope : ∑ k ∈ Finset.Icc (M + 1) (M + L - 1), B * (w k - w (k + 1)) =
        B * (w (M + 1) - w (M + L)) := by
      rw [← Finset.mul_sum]
      congr 1
      have h := sum_Icc_sub_succ_nat w (a := M + 1) (b := M + L - 1) (by omega)
      rwa [show M + L - 1 + 1 = M + L by omega] at h
    linarith

/-- Abel partial summation with `1 / √n` weights over `Finset.Icc (M + 1) (M + L)` (`ℕ`). -/
lemma abel_summation_inv_sqrt_bound {M L : ℕ} {z : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k ∈ Finset.Icc (M + 1) (M + L),
      ‖∑ n ∈ Finset.Icc (M + 1) k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), z n / (Real.sqrt n : ℂ)‖ ≤
      B / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
  let w : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹
  have hrew : ∑ n ∈ Finset.Icc (M + 1) (M + L), z n / (Real.sqrt n : ℂ) =
      ∑ n ∈ Finset.Icc (M + 1) (M + L), z n * (w n : ℂ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [w, div_eq_mul_inv]
  rw [hrew, div_eq_mul_inv]
  refine abel_summation_weight_bound (w := w) hB (fun k _ => by positivity) ?_ hS
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
  have hk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k + 1))
  exact inv_anti₀ hk_pos hk_le

/-- Abel partial summation with `1 / √n` weights over `Finset.Icc (⌊a⌋ + 1) ⌊b⌋` (`ℤ`). -/
lemma abel_summation_Icc_floor_inv_sqrt_bound {a b : ℝ} {z : ℤ → ℂ} {B : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (hS : ∀ k ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋,
      ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, z n / (Real.sqrt (n : ℝ) : ℂ)‖ ≤
      B / Real.sqrt a := by
  by_cases hle : ⌊b⌋ < ⌊a⌋ + 1
  · have hempty : Finset.Icc (⌊a⌋ + 1) ⌊b⌋ = ∅ := Finset.Icc_eq_empty_of_lt hle
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hle
    have hfa_nonneg : 0 ≤ ⌊a⌋ := Int.floor_nonneg.2 ha.le
    let M : ℕ := ⌊a⌋.toNat
    let L : ℕ := (⌊b⌋ - ⌊a⌋).toNat
    have hM : (M : ℤ) = ⌊a⌋ := Int.toNat_of_nonneg hfa_nonneg
    have hML : ((M + L : ℕ) : ℤ) = ⌊b⌋ := by
      dsimp [M, L]; omega
    have hM1 : ((M + 1 : ℕ) : ℤ) = ⌊a⌋ + 1 := by
      push_cast; rw [hM]
    have h_reindex : ∑ n ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋, z n / (Real.sqrt (n : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc (M + 1) (M + L), z (n : ℤ) / (Real.sqrt n : ℂ) := by
      rw [← hM1, ← hML]
      simpa using sum_Icc_int_eq_nat (M + 1) (M + L) (fun n => z n / (Real.sqrt (n : ℝ) : ℂ))
    rw [h_reindex]
    have hS' : ∀ k ∈ Finset.Icc (M + 1) (M + L),
        ‖∑ n ∈ Finset.Icc (M + 1) k, z (n : ℤ)‖ ≤ B := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_mem : (k : ℤ) ∈ Finset.Icc (⌊a⌋ + 1) ⌊b⌋ := by
        rw [Finset.mem_Icc, ← hM1, ← hML]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have h_eq : ∑ n ∈ Finset.Icc (M + 1) k, z (n : ℤ) =
          ∑ n ∈ Finset.Icc (⌊a⌋ + 1) (k : ℤ), z n := by
        rw [← hM1, sum_Icc_int_eq_nat]
      rw [h_eq]
      exact hS (k : ℤ) hk_mem
    refine (abel_summation_inv_sqrt_bound hB hS').trans ?_
    have hlt : a < ((M + 1 : ℕ) : ℝ) := by
      have : ((M + 1 : ℕ) : ℝ) = ((⌊a⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast hM1
      rw [this]
      push_cast
      exact Int.lt_floor_add_one a
    exact div_le_div_of_nonneg_left hB (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hlt.le)

/-- Abel partial summation with `(n : ℝ) ^ (-σ)` weights (`0 ≤ σ`) over `Icc (M + 1) (M + L)`. -/
lemma abel_summation_rpow_neg_bound {M L : ℕ} {z : ℕ → ℂ} {σ B : ℝ}
    (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hS : ∀ k ∈ Finset.Icc (M + 1) (M + L),
      ‖∑ n ∈ Finset.Icc (M + 1) k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), z n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤
      B * ((M + 1 : ℕ) : ℝ) ^ (-σ) := by
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ)
  refine abel_summation_weight_bound (w := w) hB (fun k _ => by positivity) ?_ hS
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
  dsimp [w]
  rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hk1_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos σ) (Real.rpow_le_rpow hk_pos.le hk_le hσ)

/-! ### `distToInteger` utilities -/

/-- Distance from `x` to the nearest integer: `min (Int.fract x) (1 - Int.fract x)`. -/
noncomputable def distToInteger (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)


/-- `distToInteger x ≥ 0`. -/
lemma distToInteger_nonneg (x : ℝ) : 0 ≤ distToInteger x := by
  refine le_min (Int.fract_nonneg x) ?_
  linarith [Int.fract_lt_one x]

/-- `distToInteger x ≤ 1 / 2`. -/
lemma distToInteger_le_half (x : ℝ) : distToInteger x ≤ 1 / 2 := by
  by_cases h : Int.fract x ≤ 1 / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- `distToInteger (x + k) = distToInteger x` for `k : ℤ`. -/
lemma distToInteger_add_int (x : ℝ) (k : ℤ) : distToInteger (x + k) = distToInteger x := by
  simp [distToInteger, Int.fract_add_intCast]

/-- `distToInteger (x - k) = distToInteger x` for `k : ℤ`. -/
lemma distToInteger_sub_int (x : ℝ) (k : ℤ) : distToInteger (x - k) = distToInteger x := by
  simp [distToInteger, Int.fract_sub_intCast]

/-- `distToInteger (-x) = distToInteger x`. -/
lemma distToInteger_neg (x : ℝ) : distToInteger (-x) = distToInteger x := by
  by_cases h : Int.fract x = 0
  · have hnx : -x = ((-⌊x⌋ : ℤ) : ℝ) := by
      have hx : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
      push_cast; linarith
    have hfn : Int.fract (-x) = 0 := by rw [hnx, Int.fract_intCast]
    simp [distToInteger, h, hfn]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
    have hlt : Int.fract x < 1 := Int.fract_lt_one x
    have hdecomp : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
    have hfloor : ⌊-x⌋ = -⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfract : Int.fract (-x) = 1 - Int.fract x := by
      change -x - (⌊-x⌋ : ℝ) = 1 - Int.fract x
      rw [hfloor]
      push_cast
      linarith
    simp only [distToInteger, hfract, sub_sub_cancel]
    exact min_comm _ _

/-- `distToInteger (k : ℝ) = 0` for `k : ℤ`. -/
lemma distToInteger_eq_zero_of_int (k : ℤ) : distToInteger (k : ℝ) = 0 := by
  simp [distToInteger, Int.fract_intCast]

/-- If `x ∈ [k + η, k + 1 - η]` with `η ≥ 0`, then `η ≤ distToInteger x`. -/
lemma distToInteger_ge_of_mem_Icc {x η : ℝ} {k : ℤ} (h1 : (k : ℝ) + η ≤ x)
    (h2 : x ≤ (k : ℝ) + 1 - η) (hη : 0 ≤ η) : η ≤ distToInteger x := by
  by_cases h0 : η = 0
  · subst h0; exact distToInteger_nonneg x
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm h0)
    have hfloor : ⌊x⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hfract : Int.fract x = x - (k : ℝ) := by
      change x - (⌊x⌋ : ℝ) = x - (k : ℝ)
      rw [hfloor]
    refine le_min ?_ ?_ <;> linarith

/-! ### Elementary exponential-sum helpers -/

/-- `exp (2πi (x + k)) = exp (2πi x)` for `k : ℤ`. -/
lemma exp_two_pi_I_add_int (x : ℝ) (k : ℤ) :
    Complex.exp (2 * π * I * (x + k)) = Complex.exp (2 * π * I * x) := by
  have h : (2 : ℂ) * π * I * ((x : ℂ) + (k : ℂ)) =
      2 * π * I * (x : ℂ) + (k : ℂ) * (2 * π * I) := by ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Negating the phase preserves the norm of an exponential sum. -/
lemma norm_sum_exp_neg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ‖∑ n ∈ s, Complex.exp (2 * π * I * (-f n))‖ =
      ‖∑ n ∈ s, Complex.exp (2 * π * I * f n)‖ := by
  have hconj : ∑ n ∈ s, Complex.exp (2 * π * I * (-f n)) =
      starRingEnd ℂ (∑ n ∈ s, Complex.exp (2 * π * I * f n)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Complex.norm_conj]

/-- Shifting the phase by `-(k * n)` (`k : ℤ`) preserves the norm of an exponential sum over `ℤ`. -/
lemma norm_sum_exp_shift_mul (s : Finset ℤ) (f : ℝ → ℝ) (k : ℤ) :
    ‖∑ n ∈ s, Complex.exp (2 * π * I * (f (n : ℝ) - k * n))‖ =
      ‖∑ n ∈ s, Complex.exp (2 * π * I * f (n : ℝ))‖ := by
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (f (n : ℝ) : ℂ) - (k : ℂ) * (n : ℂ) =
      (f (n : ℝ) : ℂ) + ((-k * n : ℤ) : ℂ) := by
    push_cast; ring
  rw [h, exp_two_pi_I_add_int]

/-- Dirichlet character conversion: `exp (2πi (-(t/(2π)) log n)) / n = n ^ (-(1 + t * I))`. -/
lemma cexp_neg_mul_log_eq_cpow {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Complex.exp (2 * π * I * (-(t / (2 * π)) * Real.log n)) / (n : ℂ) =
      (n : ℂ) ^ (-(1 + t * I)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlogn : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  rw [Complex.cpow_def_of_ne_zero hn0, hlogn]
  have hexp : ((Real.log n : ℝ) : ℂ) * -(1 + (t : ℂ) * I) =
      -((Real.log n : ℝ) : ℂ) + 2 * π * I * (-((t : ℂ) / (2 * π)) * (Real.log n : ℝ)) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring
  rw [hexp, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
    Real.exp_log (by positivity : (0 : ℝ) < n), Complex.ofReal_natCast]
  push_cast
  rw [div_eq_mul_inv, mul_comm]


/-- General Dirichlet character conversion:
`exp (2πi ((u / (2π)) log n)) * (n : ℝ) ^ σ = n ^ ((σ : ℂ) + u * I)`. -/
lemma cexp_mul_log_rpow_eq_cpow {n : ℕ} (hn : 0 < n) (σ u : ℝ) :
    Complex.exp (2 * π * I * ((u / (2 * π)) * Real.log n)) * (((n : ℝ) ^ σ : ℝ) : ℂ) =
      (n : ℂ) ^ ((σ : ℂ) + u * I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogn : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn0, hlogn]
  have hexp : ((Real.log n : ℝ) : ℂ) * ((σ : ℂ) + (u : ℂ) * I) =
      ((Real.log n * σ : ℝ) : ℂ) +
        2 * π * I * (((u : ℂ) / (2 * π)) * (Real.log n : ℝ)) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos, mul_comm]

/-- Dirichlet character conversion on `σ = 1 / 2`:
`exp (2πi (-(t / (2π)) log n)) / √n = n ^ (-(1 / 2 + t * I))`. -/
lemma cexp_neg_mul_log_half_eq_cpow {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Complex.exp (2 * π * I * (-(t / (2 * π)) * Real.log n)) / (Real.sqrt n : ℂ) =
      (n : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  have h1 : (2 : ℂ) * π * I * (-(t / (2 * π)) * Real.log n) =
      2 * π * I * ((((-t : ℝ) : ℂ) / (2 * π)) * Real.log n) := by
    push_cast; ring
  have h2 : -((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, hsqrt, h1, h2]
  exact cexp_mul_log_rpow_eq_cpow hn (-(1 / 2 : ℝ)) (-t)

/-- Conjugate Dirichlet character conversion on `σ = 1 / 2`:
`exp (2πi ((t / (2π)) log n)) / √n = n ^ (-(1 / 2) + t * I)`. -/
lemma cexp_pos_mul_log_half_eq_cpow {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Complex.exp (2 * π * I * ((t / (2 * π)) * Real.log n)) / (Real.sqrt n : ℂ) =
      (n : ℂ) ^ (-(1 / 2 : ℂ) + t * I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  have h2 : -(1 / 2 : ℂ) + (t : ℂ) * I =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, hsqrt, h2]
  exact cexp_mul_log_rpow_eq_cpow hn (-(1 / 2 : ℝ)) t

/-- General Dirichlet character conversion:
`exp (2πi (-(t / (2π)) log n)) * (n : ℝ) ^ (-σ) = n ^ (-(σ + t * I))`. -/
lemma cexp_neg_mul_log_rpow_eq_cpow {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    Complex.exp (2 * π * I * (-(t / (2 * π)) * Real.log n)) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      (n : ℂ) ^ (-((σ : ℂ) + t * I)) := by
  have h1 : (2 : ℂ) * π * I * (-(t / (2 * π)) * Real.log n) =
      2 * π * I * ((((-t : ℝ) : ℂ) / (2 * π)) * Real.log n) := by
    push_cast; ring
  have h2 : -((σ : ℂ) + (t : ℂ) * I) = ((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, h2]
  exact cexp_mul_log_rpow_eq_cpow hn (-σ) (-t)

/-! ### Numerical constant helpers -/

/-- `0.40546 < log (3 / 2)`. -/
lemma log_three_div_two_gt : (0.40546 : ℝ) < Real.log (3 / 2) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- `1.50407 < log (9 / 2)`. -/
lemma log_nine_div_two_gt : (1.50407 : ℝ) < Real.log (9 / 2) := by
  have h9 : (9 : ℝ) / 2 = 3 ^ 2 / 2 := by norm_num
  rw [h9, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- `log 47 ≤ 3.86`. -/
lemma log_47_le : Real.log 47 ≤ 3.86 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp1 : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp3 : (2.71828 : ℝ) ^ 3 ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71828) hexp1 3
    rwa [← Real.exp_nat_mul, mul_one] at h
  have hexp086 : ∑ i ∈ Finset.range 5, (0.86 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤
      Real.exp 0.86 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hsum_val : (2.34 : ℝ) ≤ ∑ i ∈ Finset.range 5, (0.86 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h386 : (3.86 : ℝ) = 3 + 0.86 := by norm_num
  rw [h386, Real.exp_add]
  have hmul : (2.71828 : ℝ) ^ 3 * 2.34 ≤ Real.exp 3 * Real.exp 0.86 :=
    mul_le_mul hexp3 (hsum_val.trans hexp086) (by norm_num) (Real.exp_pos 3).le
  linarith [show (47 : ℝ) ≤ (2.71828 : ℝ) ^ 3 * 2.34 by norm_num]

/-- `5.7 < exp 1.75`. -/
lemma exp_1_75_gt : (5.7 : ℝ) < Real.exp 1.75 := by
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.75) 6
  have hsum : (5.7 : ℝ) < ∑ i ∈ Finset.range 6, (1.75 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hsum.trans_le hexp

end Hiary
