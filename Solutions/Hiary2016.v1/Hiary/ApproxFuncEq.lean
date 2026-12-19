/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Hiary.EulerMaclaurin6
import Hiary.GammaIntegral
import Hiary.OscillatoryIBP
import Hiary.ApproxFuncEqHelper

/-!
# Approximate Functional Equation on the Critical Line (`Hiary/ApproxFuncEq.lean`)

Exports:
- `approx_func_eq_half_line`: explicit Riemann–Siegel-type bound for `114 ≤ t`
- `approx_func_eq_large`: simplified bound `+ 1 / 2` for `10^9 ≤ t`
-/

namespace Hiary

open Complex Real MeasureTheory intervalIntegral Filter
open scoped BigOperators Topology

/-! ### Conjugation, continuity, and tsum-splitting helpers -/

private lemma cpow_conj_nat {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (starRingEnd ℂ) ((n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
      (n : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn0.le]
    exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (n : ℂ) (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) harg
  have hc1 : (starRingEnd ℂ) (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      -(1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
    simp only [map_sub, map_neg, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hc2 : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := by simp
  rw [hc1, hc2] at h
  exact h.symm

private lemma norm_sum_universal_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N,
        universalOscConst t *
          Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
          ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ := by
  let c : ℂ := universalOscConst t *
    Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ))
  have hfactor :
      ∑ k ∈ Finset.Icc 1 N,
        c * ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      c * ∑ k ∈ Finset.Icc 1 N, ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [Finset.mul_sum]
  have hc_norm : ‖c‖ ≤ 1 := by
    dsimp [c]
    rw [norm_mul]
    have hexp : ‖Complex.exp
        (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(t : ℂ) * Complex.I *
          ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    rw [hexp, mul_one]
    exact norm_universalOscConst_le_one ht
  have hconj :
      ‖∑ k ∈ Finset.Icc 1 N, ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ =
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ := by
    have hsum :
        ∑ k ∈ Finset.Icc 1 N, ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        (starRingEnd ℂ) (∑ n ∈ Finset.Icc 1 N,
          (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      exact (cpow_conj_nat hn.1 t).symm
    rw [hsum, Complex.norm_conj]
  change ‖∑ k ∈ Finset.Icc 1 N, c * ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ _
  rw [hfactor, norm_mul, hconj]
  exact mul_le_of_le_one_left (norm_nonneg _) hc_norm

private lemma continuousOn_w_osc (t : ℝ) (N M : ℕ) (k : ℤ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    ContinuousOn
      (fun x : ℝ => ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x)))
      (Set.Icc a b) := fun x hx => by
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have h0 : ContinuousWithinAt (fun y : ℝ => ((cutoffWindow N M y : ℝ) : ℂ))
      (Set.Icc a b) x :=
    (Complex.continuous_ofReal.comp (continuous_cutoffWindow N M)).continuousAt.continuousWithinAt
  have h1 : ContinuousWithinAt (fun y : ℝ => (y : ℂ) ^ (-(1 / 2 : ℂ))) (Set.Icc a b) x :=
    (hasDerivAt_ofReal_cpow_const hx0.ne' (by norm_num : -(1 / 2 : ℂ) ≠ 0)).continuousAt
      |>.continuousWithinAt
  have h2 : ContinuousWithinAt
      (fun y : ℝ => Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * y - t * Real.log y)))
      (Set.Icc a b) x := by
    have hd : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k : ℝ) * y - t * Real.log y)
        (2 * Real.pi * (k : ℝ) - t / x) x := by
      have h := ((hasDerivAt_id' x).const_mul (2 * Real.pi * (k : ℝ))).sub
        ((Real.hasDerivAt_log hx0.ne').const_mul t)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv
        (by simp [div_eq_mul_inv])
    have hcexp : ContinuousWithinAt _ (Set.Icc a b) x :=
      (hd.ofReal_comp.const_mul Complex.I).cexp.continuousAt.continuousWithinAt
    refine hcexp.congr (fun y _ => ?_) ?_
    · push_cast; rfl
    · push_cast; rfl
  exact (h0.mul h1).mul h2

private lemma tsum_int_split (g : ℤ → ℂ) (hg : Summable g) (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℤ, g k =
      g 0 + (∑ k ∈ Finset.Icc 1 N, g (k : ℤ)) +
        g ((N + 1 : ℕ) : ℤ) + g ((N + 2 : ℕ) : ℤ) +
        (∑' j : ℕ, g (-((j + 1 : ℕ) : ℤ))) +
        (∑' j : ℕ, g ((N + 3 + j : ℕ) : ℤ)) := by
  let A : Set ℤ := {k : ℤ | k < 0}
  let B : Set ℤ := {k : ℤ | 0 ≤ k ∧ k ≤ ((N + 2 : ℕ) : ℤ)}
  let C : Set ℤ := {k : ℤ | ((N + 3 : ℕ) : ℤ) ≤ k}
  have hgA : Summable (A.indicator g) := hg.indicator A
  have hgB : Summable (B.indicator g) := hg.indicator B
  have hgC : Summable (C.indicator g) := hg.indicator C
  have hpt : g = fun k => A.indicator g k + B.indicator g k + C.indicator g k := by
    funext k
    by_cases hk1 : k < 0
    · have hkA : k ∈ A := hk1
      have hkB : k ∉ B := by change ¬(0 ≤ k ∧ k ≤ ((N + 2 : ℕ) : ℤ)); omega
      have hkC : k ∉ C := by change ¬(((N + 3 : ℕ) : ℤ) ≤ k); omega
      simp [Set.indicator_of_mem hkA, Set.indicator_of_notMem hkB,
        Set.indicator_of_notMem hkC]
    · have hkA : k ∉ A := hk1
      by_cases hk2 : k ≤ ((N + 2 : ℕ) : ℤ)
      · have hkB : k ∈ B := ⟨by omega, hk2⟩
        have hkC : k ∉ C := by change ¬(((N + 3 : ℕ) : ℤ) ≤ k); omega
        simp [Set.indicator_of_notMem hkA, Set.indicator_of_mem hkB,
          Set.indicator_of_notMem hkC]
      · have hkC : k ∈ C := by change ((N + 3 : ℕ) : ℤ) ≤ k; omega
        have hkB : k ∉ B := by change ¬(0 ≤ k ∧ k ≤ ((N + 2 : ℕ) : ℤ)); omega
        simp [Set.indicator_of_notMem hkA, Set.indicator_of_notMem hkB,
          Set.indicator_of_mem hkC]
  have htsum_split : ∑' k : ℤ, g k =
      (∑' k : ℤ, A.indicator g k) + (∑' k : ℤ, B.indicator g k) +
        (∑' k : ℤ, C.indicator g k) := by
    calc ∑' k : ℤ, g k = ∑' k : ℤ, (A.indicator g k + B.indicator g k + C.indicator g k) := by
          conv_lhs => rw [hpt]
      _ = (∑' k : ℤ, (A.indicator g k + B.indicator g k)) + (∑' k : ℤ, C.indicator g k) :=
          (hgA.add hgB).tsum_add hgC
      _ = (∑' k : ℤ, A.indicator g k) + (∑' k : ℤ, B.indicator g k) +
            (∑' k : ℤ, C.indicator g k) := by rw [hgA.tsum_add hgB]
  have hA_eq : ∑' k : ℤ, A.indicator g k = ∑' j : ℕ, g (-((j + 1 : ℕ) : ℤ)) := by
    let e : ℕ ≃ A :=
      { toFun := fun j => ⟨-((j + 1 : ℕ) : ℤ), by change -((j + 1 : ℕ) : ℤ) < 0; omega⟩
        invFun := fun k => Int.natAbs k.1 - 1
        left_inv := fun j => by simp; omega
        right_inv := fun k => by
          ext
          dsimp only
          have hk : k.1 < 0 := k.2
          have h1 : 1 ≤ Int.natAbs k.1 := Int.natAbs_pos.mpr hk.ne
          have h2 : (Int.natAbs k.1 : ℤ) = -k.1 := Int.ofNat_natAbs_of_nonpos hk.le
          rw [Nat.sub_add_cancel h1]
          linarith }
    rw [← tsum_subtype A g, ← e.tsum_eq (fun x : A => g x.1)]
    rfl
  have hC_eq : ∑' k : ℤ, C.indicator g k = ∑' j : ℕ, g ((N + 3 + j : ℕ) : ℤ) := by
    let e : ℕ ≃ C :=
      { toFun := fun j => ⟨((N + 3 + j : ℕ) : ℤ), by change ((N + 3 : ℕ) : ℤ) ≤ _; omega⟩
        invFun := fun k => Int.toNat (k.1 - ((N + 3 : ℕ) : ℤ))
        left_inv := fun j => by simp
        right_inv := fun k => by
          ext
          dsimp only
          have hk : ((N + 3 : ℕ) : ℤ) ≤ k.1 := k.2
          push_cast
          rw [Int.toNat_of_nonneg (by omega)]
          ring }
    rw [← tsum_subtype C g, ← e.tsum_eq (fun x : C => g x.1)]
    rfl
  have hB_eq : ∑' k : ℤ, B.indicator g k =
      g 0 + (∑ k ∈ Finset.Icc 1 N, g (k : ℤ)) +
        g ((N + 1 : ℕ) : ℤ) + g ((N + 2 : ℕ) : ℤ) := by
    have hfin : ∑' k : ℤ, B.indicator g k =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((N + 2 : ℕ) : ℤ), B.indicator g k := by
      refine tsum_eq_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact Set.indicator_of_notMem (by change ¬(0 ≤ k ∧ k ≤ ((N + 2 : ℕ) : ℤ)); exact hk) g
    have hcongr : ∑ k ∈ Finset.Icc (0 : ℤ) ((N + 2 : ℕ) : ℤ), B.indicator g k =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((N + 2 : ℕ) : ℤ), g k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hkB : k ∈ B := hk
      exact Set.indicator_of_mem hkB g
    have hIcc_nat : ∑ k ∈ Finset.Icc (0 : ℤ) ((N + 2 : ℕ) : ℤ), g k =
        ∑ k ∈ Finset.Icc 0 (N + 2), g (k : ℤ) := by
      simpa using (sum_Icc_int_eq_nat 0 (N + 2) g)
    have hsplit : ∑ k ∈ Finset.Icc 0 (N + 2), g (k : ℤ) =
        g 0 + (∑ k ∈ Finset.Icc 1 N, g (k : ℤ)) +
          g ((N + 1 : ℕ) : ℤ) + g ((N + 2 : ℕ) : ℤ) := by
      have h0 : Finset.Icc 0 (N + 2) = insert 0 (Finset.Icc 1 (N + 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h0_not : 0 ∉ Finset.Icc 1 (N + 2) := by simp
      rw [h0, Finset.sum_insert h0_not, Nat.cast_zero]
      have h2 : ∑ k ∈ Finset.Icc 1 (N + 2), g (k : ℤ) =
          (∑ k ∈ Finset.Icc 1 (N + 1), g (k : ℤ)) + g ((N + 2 : ℕ) : ℤ) := by
        rw [← Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2)]
      have h3 : ∑ k ∈ Finset.Icc 1 (N + 1), g (k : ℤ) =
          (∑ k ∈ Finset.Icc 1 N, g (k : ℤ)) + g ((N + 1 : ℕ) : ℤ) := by
        rw [← Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      rw [h2, h3]; ring
    rw [hfin, hcongr, hIcc_nat, hsplit]
  rw [htsum_split, hA_eq, hB_eq, hC_eq]
  ring

/-! ### Triangle decomposition of `riemannZeta (1 / 2 + t * I)` -/

private lemma zeta_split_triangle {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 2 ≤ M)
    (hs_neg : Summable (fun j : ℕ => ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖))
    (hs_pos : Summable (fun j : ℕ => ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖)) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤
      2 * ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ +
        ‖riemannZeta (1 / 2 + t * Complex.I) - em6Main M (1 / 2 + t * Complex.I)‖ +
        ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
            ((M : ℂ) / ((1 / 2 : ℂ) + t * Complex.I - 1)) + oscMode t N M 0‖ +
        ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
            (1 / 2 + (1 / 2 + t * Complex.I) / (12 * (M : ℂ)) -
              (1 / 2 + t * Complex.I) * ((1 / 2 : ℂ) + t * Complex.I + 1) *
                ((1 / 2 : ℂ) + t * Complex.I + 2) / (720 * (M : ℂ) ^ 3))‖ +
        ∑ k ∈ Finset.Icc 1 N,
          ‖oscMode t N M (k : ℤ) -
            universalOscConst t *
              Complex.exp
                (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
              ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖oscMode t N M ((N + 1 : ℕ) : ℤ)‖ + ‖oscMode t N M ((N + 2 : ℕ) : ℤ)‖ +
        ∑' j : ℕ, ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ +
        ∑' j : ℕ, ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs_neg_eq : -s = -(1 / 2 : ℂ) - (t : ℂ) * Complex.I := by dsimp [s]; ring
  let univ : ℕ → ℂ := fun k =>
    universalOscConst t *
      Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
      ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  have hIco_split :
      ∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-s) =
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) +
          ∑ n ∈ Finset.Icc (N + 1) (M - 1), (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (M - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Ico 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (M - 1) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hunion, Finset.sum_union hdisj]
    simp_rw [hs_neg_eq]
  have hpois := poisson_tail_sum ht hN hNM
  have htsum := tsum_int_split (oscMode t N M) (summable_oscMode ht hN hNM) N hN
  have hfac_eq :
      (M : ℂ) ^ (-s) * em6Factor M s =
        ((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
            ((M : ℂ) / ((1 / 2 : ℂ) + t * Complex.I - 1)) +
          ((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
            (1 / 2 + (1 / 2 + t * Complex.I) / (12 * (M : ℂ)) -
              (1 / 2 + t * Complex.I) * ((1 / 2 : ℂ) + t * Complex.I + 1) *
                ((1 / 2 : ℂ) + t * Complex.I + 2) / (720 * (M : ℂ) ^ 3)) := by
    dsimp [em6Factor]; rw [hs_neg_eq]; dsimp [s]; ring
  have hzeta_eq :
      riemannZeta s =
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) +
          (∑ k ∈ Finset.Icc 1 N, univ k) +
          (riemannZeta s - em6Main M s) +
          (((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
              ((M : ℂ) / ((1 / 2 : ℂ) + t * Complex.I - 1)) + oscMode t N M 0) +
          (((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
              (1 / 2 + (1 / 2 + t * Complex.I) / (12 * (M : ℂ)) -
                (1 / 2 + t * Complex.I) * ((1 / 2 : ℂ) + t * Complex.I + 1) *
                  ((1 / 2 : ℂ) + t * Complex.I + 2) / (720 * (M : ℂ) ^ 3))) +
          (∑ k ∈ Finset.Icc 1 N, (oscMode t N M (k : ℤ) - univ k)) +
          oscMode t N M ((N + 1 : ℕ) : ℤ) + oscMode t N M ((N + 2 : ℕ) : ℤ) +
          (∑' j : ℕ, oscMode t N M (-((j + 1 : ℕ) : ℤ))) +
          (∑' j : ℕ, oscMode t N M ((N + 3 + j : ℕ) : ℤ)) := by
    have h1 : riemannZeta s = (riemannZeta s - em6Main M s) + em6Main M s := by ring
    have h2 :
        em6Main M s = (∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-s)) + (M : ℂ) ^ (-s) * em6Factor M s :=
      rfl
    have hsum_split :
        ∑ k ∈ Finset.Icc 1 N, oscMode t N M (k : ℤ) =
          (∑ k ∈ Finset.Icc 1 N, univ k) +
            ∑ k ∈ Finset.Icc 1 N, (oscMode t N M (k : ℤ) - univ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, hIco_split, hpois, htsum, hfac_eq, hsum_split]
    ring
  have hneg_norm :
      ‖∑' j : ℕ, oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ ≤
        ∑' j : ℕ, ‖oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ :=
    norm_tsum_le_tsum_norm hs_neg
  have hpos_norm :
      ‖∑' j : ℕ, oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ ≤
        ∑' j : ℕ, ‖oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ :=
    norm_tsum_le_tsum_norm hs_pos
  have huniv_norm := norm_sum_universal_le ht N
  have hmain_diff : ‖∑ k ∈ Finset.Icc 1 N, (oscMode t N M (k : ℤ) - univ k)‖ ≤
      ∑ k ∈ Finset.Icc 1 N, ‖oscMode t N M (k : ℤ) - univ k‖ := norm_sum_le _ _
  have htri :
      ‖riemannZeta s‖ ≤
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ +
          ‖∑ k ∈ Finset.Icc 1 N, univ k‖ +
          ‖riemannZeta s - em6Main M s‖ +
          ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
              ((M : ℂ) / ((1 / 2 : ℂ) + t * Complex.I - 1)) + oscMode t N M 0‖ +
          ‖((M : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)) *
              (1 / 2 + (1 / 2 + t * Complex.I) / (12 * (M : ℂ)) -
                (1 / 2 + t * Complex.I) * ((1 / 2 : ℂ) + t * Complex.I + 1) *
                  ((1 / 2 : ℂ) + t * Complex.I + 2) / (720 * (M : ℂ) ^ 3))‖ +
          ‖∑ k ∈ Finset.Icc 1 N, (oscMode t N M (k : ℤ) - univ k)‖ +
          ‖oscMode t N M ((N + 1 : ℕ) : ℤ)‖ + ‖oscMode t N M ((N + 2 : ℕ) : ℤ)‖ +
          ‖∑' j : ℕ, oscMode t N M (-((j + 1 : ℕ) : ℤ))‖ +
          ‖∑' j : ℕ, oscMode t N M ((N + 3 + j : ℕ) : ℤ)‖ := by
    conv_lhs => rw [hzeta_eq]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  linarith [htri, huniv_norm, hmain_diff, hneg_norm, hpos_norm]

/-! ### Elementary rational tail-bound helpers -/

private lemma two_sqrt_div_two_pi_le {N a c d B : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (hd : 0 < d)
    {den : ℝ} (hsqrt : N + a ≤ c ^ 2 * N) (hden : d * N ≤ den) (hB : c / (3.1415 * d) ≤ B) :
    2 * Real.sqrt (N + a) / (2 * Real.pi * den) ≤ B / Real.sqrt N := by
  have hsq : Real.sqrt (N + a) ≤ c * Real.sqrt N := by
    calc Real.sqrt (N + a) ≤ Real.sqrt (c ^ 2 * N) := Real.sqrt_le_sqrt hsqrt
      _ = Real.sqrt (c ^ 2) * Real.sqrt N := Real.sqrt_mul (sq_nonneg c) N
      _ = c * Real.sqrt N := by rw [Real.sqrt_sq hc]
  have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hden_pi : 2 * 3.1415 * (d * N) ≤ 2 * Real.pi * den :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num)) hden (by positivity) (by positivity)
  have hdiv1 : 2 * Real.sqrt (N + a) / (2 * Real.pi * den) ≤
      2 * (c * Real.sqrt N) / (2 * 3.1415 * (d * N)) :=
    div_le_div₀ (by positivity) (by linarith [hsq]) (by positivity) hden_pi
  have hsq_sq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have heq : 2 * (c * Real.sqrt N) / (2 * 3.1415 * (d * N)) =
      (c / (3.1415 * d)) / Real.sqrt N := by
    calc 2 * (c * Real.sqrt N) / (2 * 3.1415 * (d * N))
        = 2 * (c * Real.sqrt N) / (2 * 3.1415 * (d * (Real.sqrt N ^ 2))) := by rw [hsq_sq]
      _ = (c / (3.1415 * d)) / Real.sqrt N := by field_simp [hsq_pos.ne']
  rw [heq] at hdiv1
  exact hdiv1.trans (div_le_div_of_nonneg_right hB (Real.sqrt_nonneg N))

private lemma osc_split_right {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    {k : ℕ} {c B_left B_right : ℝ} (hNc : (N : ℝ) ≤ c) (hcM : c ≤ (M : ℝ) - 1)
    (hφ : t < 2 * Real.pi * (k : ℝ) * c)
    (hL : ‖∫ x in (N : ℝ)..c, ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ ≤ B_left)
    (hR : 2 * Real.sqrt c / (2 * Real.pi * (k : ℝ) * c - t) ≤ B_right) :
    ‖oscMode t N M (k : ℤ)‖ ≤ B_left + B_right := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc_pos : 0 < c := lt_of_lt_of_le hN_pos hNc
  have hcM0 : c ≤ M := hcM.trans (by linarith)
  let f : ℝ → ℂ := fun x =>
    ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))
  have hc1 : ContinuousOn f (Set.Icc (N : ℝ) c) := by
    simpa [f] using continuousOn_w_osc t N M (k : ℤ) c hN_pos
  have hc2 : ContinuousOn f (Set.Icc c (M : ℝ)) := by
    simpa [f] using continuousOn_w_osc t N M (k : ℤ) (M : ℝ) hc_pos
  have hi1 : IntervalIntegrable f MeasureTheory.volume (N : ℝ) c :=
    hc1.intervalIntegrable_of_Icc hNc
  have hi2 : IntervalIntegrable f MeasureTheory.volume c (M : ℝ) :=
    hc2.intervalIntegrable_of_Icc hcM0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hmode : oscMode t N M (k : ℤ) = ∫ x in (N : ℝ)..(M : ℝ), f x := by
    dsimp [oscMode, f]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast; ring
  have hR_raw := norm_oscMode_right_part_le ht hN hNM hNc hcM hφ
  have hR' : ‖∫ x in c..(M : ℝ), f x‖ ≤ B_right := by
    refine (le_trans ?_ hR_raw).trans hR
    refine le_of_eq (congrArg norm ?_)
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp [f]
  have hL' : ‖∫ x in (N : ℝ)..c, f x‖ ≤ B_left := by
    refine (le_trans ?_ hL).trans le_rfl
    refine le_of_eq (congrArg norm ?_)
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp [f]
  rw [hmode, ← hsplit]
  exact (norm_add_le _ _).trans (add_le_add hL' hR')

/-! ### Sum of `1 ≤ k ≤ N` stationary-phase errors and Case A / Case B mode bounds -/

private lemma sum_Icc_1_N_diff_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M)
    {c_m1 c_N B_m1 B_N : ℝ}
    (hc_m1_lo : 0 < c_m1) (hc_m1_hi : c_m1 ≤ (N : ℝ) + 1)
    (hφ_m1 : 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * c_m1 < t)
    (h_m1 :
      2 * Real.sqrt c_m1 / (t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * c_m1) +
          ‖∫ x in c_m1..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
              ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
              Complex.exp (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
        B_m1)
    (hc_N_lo : 0 < c_N) (hc_N_hi : c_N ≤ (N : ℝ) + 1)
    (hφ_N : 2 * Real.pi * (N : ℝ) * c_N < t)
    (h_N :
      2 * Real.sqrt c_N / (t - 2 * Real.pi * (N : ℝ) * c_N) +
          ‖∫ x in c_N..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
              ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
              Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
        B_N) :
    ∑ k ∈ Finset.Icc 1 N,
        ‖oscMode t N M (k : ℤ) -
          universalOscConst t *
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
            ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) +
        B_m1 + B_N +
        ∑ k ∈ Finset.Icc 1 N,
          2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * (k : ℝ) * ((M : ℝ) - 1) - t) := by
  have ht0 : 0 < t := by linarith
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
    have := (mul_le_mul_of_nonneg_left hN_hi (by positivity : 0 ≤ 2 * Real.pi))
    rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
  have hM1_gt_t : t < 2 * Real.pi * ((M : ℝ) - 1) := by
    have hM_ge : (12996 : ℝ) ≤ M := by nlinarith
    nlinarith
  have hsplit_main :
      Finset.Icc 1 N = insert N (insert (N - 1) (Finset.Icc 1 (N - 2))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hN_not : N ∉ insert (N - 1) (Finset.Icc 1 (N - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hm1_not : N - 1 ∉ Finset.Icc 1 (N - 2) := by
    simp only [Finset.mem_Icc]; omega
  let diff : ℕ → ℝ := fun k =>
    ‖oscMode t N M (k : ℤ) -
      universalOscConst t *
        Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
        ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
  let rtail : ℕ → ℝ := fun k =>
    2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * (k : ℝ) * ((M : ℝ) - 1) - t)
  have hbulk : ∀ k ∈ Finset.Icc 1 (N - 2),
      diff k ≤ 2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1)) +
        rtail k := fun k hk => by
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk_le : (k : ℝ) ≤ (N : ℝ) - 2 := by
      have hk_nat : (k : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hk.2
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hk_nat
      exact hk_nat
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hφ_lo : 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1) < t := by
      have hquad : (k : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.pi_pos]
    have hφ_hi : t < 2 * Real.pi * (k : ℝ) * ((M : ℝ) - 1) := by
      have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
        have : (12996 : ℝ) ≤ M := by nlinarith
        linarith
      nlinarith [Real.pi_pos]
    have hmid0 :
        ‖∫ x in ((N : ℝ) + 1)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))‖ ≤ 0 := by
      rw [intervalIntegral.integral_same, norm_zero]
    have hb := norm_oscMode_sub_universal_le ht0 (by omega : 1 ≤ N) hNM hk.1
      (c := (N : ℝ) + 1) (by positivity) le_rfl hφ_lo hφ_hi hmid0
    linarith [hb]
  have hm1_hi : t < 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((M : ℝ) - 1) := by
    have hk1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (12996 : ℝ) ≤ M := by nlinarith
      linarith
    nlinarith [Real.pi_pos]
  have hN_hi_φ : t < 2 * Real.pi * (N : ℝ) * ((M : ℝ) - 1) := by
    have hk1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (12996 : ℝ) ≤ M := by nlinarith
      linarith
    nlinarith [Real.pi_pos]
  have h_km1 := norm_oscMode_sub_universal_le ht0 (by omega : 1 ≤ N) hNM (by omega : 1 ≤ N - 1)
    hc_m1_lo hc_m1_hi hφ_m1 hm1_hi le_rfl
  have h_kN := norm_oscMode_sub_universal_le ht0 (by omega : 1 ≤ N) hNM (by omega : 1 ≤ N)
    hc_N_lo hc_N_hi hφ_N hN_hi_φ le_rfl
  have hsum_bulk :
      ∑ k ∈ Finset.Icc 1 (N - 2), diff k ≤
        (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) +
          ∑ k ∈ Finset.Icc 1 (N - 2), rtail k := by
    calc ∑ k ∈ Finset.Icc 1 (N - 2), diff k
        ≤ ∑ k ∈ Finset.Icc 1 (N - 2),
            (2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1)) +
              rtail k) := Finset.sum_le_sum hbulk
      _ = (∑ k ∈ Finset.Icc 1 (N - 2),
              2 * Real.sqrt ((N : ℝ) + 1) / (t - 2 * Real.pi * (k : ℝ) * ((N : ℝ) + 1))) +
            ∑ k ∈ Finset.Icc 1 (N - 2), rtail k := Finset.sum_add_distrib
      _ ≤ (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) +
            ∑ k ∈ Finset.Icc 1 (N - 2), rtail k :=
          add_le_add (sum_left_tails_le hN ht_ge) le_rfl
  change ∑ k ∈ Finset.Icc 1 N, diff k ≤
    (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) + B_m1 + B_N +
      ∑ k ∈ Finset.Icc 1 N, rtail k
  dsimp only [diff, rtail] at hsum_bulk
  rw [hsplit_main, Finset.sum_insert hN_not, Finset.sum_insert hm1_not,
    Finset.sum_insert hN_not, Finset.sum_insert hm1_not]
  dsimp only [diff, rtail]
  linarith only [hsum_bulk, h_km1, h_kN, h_m1, h_N]

private lemma caseA_m1_le {t : ℝ} {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hNM : N + 2 ≤ M) :
    2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 11 / 20) < t ∧
      2 * Real.sqrt ((N : ℝ) + 11 / 20) /
          (t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 11 / 20)) +
        ‖∫ x in ((N : ℝ) + 11 / 20)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp
              (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
        (76 / 100 + 56 / 1000 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
    have := mul_le_mul_of_nonneg_left hN_hi (by positivity : 0 ≤ 2 * Real.pi)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
  have hm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hφ : 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 11 / 20) < t := by
    rw [hm1_cast]
    have hq : ((N : ℝ) - 1) * ((N : ℝ) + 11 / 20) < (N : ℝ) ^ 2 := by nlinarith only [hN4]
    nlinarith only [hq, ht_ge, Real.pi_pos]
  have hleft :
      2 * Real.sqrt ((N : ℝ) + 11 / 20) /
          (t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 11 / 20)) ≤
        (76 / 100 : ℝ) / Real.sqrt N := by
    have hden : 2 * Real.pi * (9 / 20 * (N : ℝ)) ≤
        t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 11 / 20) := by
      rw [hm1_cast]
      have hq : 9 / 20 * (N : ℝ) ≤ (N : ℝ) ^ 2 - ((N : ℝ) - 1) * ((N : ℝ) + 11 / 20) := by
        linarith
      nlinarith only [hq, ht_ge, Real.pi_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (two_sqrt_div_two_pi_le hN_pos (by norm_num) (by norm_num)
        (c := 107 / 100) (d := 9 / 20) (by nlinarith only [hN4]) le_rfl (by norm_num))
  have hmid :
      ‖∫ x in ((N : ℝ) + 11 / 20)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp
            (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
        (56 / 1000 : ℝ) / Real.sqrt N := by
    have hraw := norm_integral_one_sub_cutoff_ge (t := t) (by omega : 1 ≤ N) hNM
      (((N - 1 : ℕ) : ℤ)) (c := (N : ℝ) + 11 / 20) (by linarith) (by linarith)
    have hcast :
        ‖∫ x in ((N : ℝ) + 11 / 20)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp
              (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
          (56 / 1000 : ℝ) / Real.sqrt ((N : ℝ) + 11 / 20) := by
      refine (le_trans ?_ hraw).trans
        (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
      refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
      push_cast; ring
    have hsq : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 11 / 20) := Real.sqrt_le_sqrt (by linarith)
    exact hcast.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hN_pos) hsq)
  refine ⟨hφ, ?_⟩
  rw [add_div]
  exact add_le_add hleft hmid

private lemma caseA_N_le {t : ℝ} {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hNM : N + 2 ≤ M) :
    2 * Real.pi * (N : ℝ) * ((N : ℝ) - 3 / 5) < t ∧
      2 * Real.sqrt ((N : ℝ) - 3 / 5) / (t - 2 * Real.pi * (N : ℝ) * ((N : ℝ) - 3 / 5)) +
        ‖∫ x in ((N : ℝ) - 3 / 5)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
        (54 / 100 + 114 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
    have := mul_le_mul_of_nonneg_left hN_hi (by positivity : 0 ≤ 2 * Real.pi)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
  have hφ : 2 * Real.pi * (N : ℝ) * ((N : ℝ) - 3 / 5) < t := by
    have hq : (N : ℝ) * ((N : ℝ) - 3 / 5) < (N : ℝ) ^ 2 := by nlinarith only [hN_pos]
    nlinarith only [hq, ht_ge, Real.pi_pos]
  have hleft :
      2 * Real.sqrt ((N : ℝ) - 3 / 5) / (t - 2 * Real.pi * (N : ℝ) * ((N : ℝ) - 3 / 5)) ≤
        (54 / 100 : ℝ) / Real.sqrt N := by
    have hden : 2 * Real.pi * (3 / 5 * (N : ℝ)) ≤
        t - 2 * Real.pi * (N : ℝ) * ((N : ℝ) - 3 / 5) := by
      have hq : 3 / 5 * (N : ℝ) ≤ (N : ℝ) ^ 2 - (N : ℝ) * ((N : ℝ) - 3 / 5) := by linarith
      nlinarith only [hq, ht_ge, Real.pi_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (two_sqrt_div_two_pi_le hN_pos (by norm_num) (by norm_num)
        (c := 1) (d := 3 / 5) (by linarith) le_rfl (by norm_num))
  have hmid :
      ‖∫ x in ((N : ℝ) - 3 / 5)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
        (114 / 100 : ℝ) / Real.sqrt N := by
    have hraw := norm_integral_one_sub_cutoff_le (t := t) (by omega : 1 ≤ N) hNM (N : ℤ)
      (c := (N : ℝ) - 3 / 5) (by linarith) (by linarith)
    have hdiff_sqrt :
        2 * (Real.sqrt N - Real.sqrt ((N : ℝ) - 3 / 5)) ≤ (12 / 19 : ℝ) / Real.sqrt N := by
      have hlo : (9 / 10 : ℝ) * Real.sqrt N ≤ Real.sqrt ((N : ℝ) - 3 / 5) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hN4])
      have hsum_pos : 0 < Real.sqrt N + Real.sqrt ((N : ℝ) - 3 / 5) := by positivity
      have hmul_eq : (Real.sqrt N - Real.sqrt ((N : ℝ) - 3 / 5)) *
          (Real.sqrt N + Real.sqrt ((N : ℝ) - 3 / 5)) = 3 / 5 := by
        have h1 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
        have h2 : Real.sqrt ((N : ℝ) - 3 / 5) ^ 2 = (N : ℝ) - 3 / 5 :=
          Real.sq_sqrt (by linarith)
        linarith only [h1, h2, show (Real.sqrt N - Real.sqrt ((N : ℝ) - 3 / 5)) *
            (Real.sqrt N + Real.sqrt ((N : ℝ) - 3 / 5)) =
            Real.sqrt N ^ 2 - Real.sqrt ((N : ℝ) - 3 / 5) ^ 2 by ring]
      have hsub_eq : 2 * (Real.sqrt N - Real.sqrt ((N : ℝ) - 3 / 5)) =
          (6 / 5 : ℝ) / (Real.sqrt N + Real.sqrt ((N : ℝ) - 3 / 5)) := by
        rw [eq_div_iff hsum_pos.ne']
        linear_combination 2 * hmul_eq
      rw [hsub_eq]
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith only [hlo] : (19 / 10 : ℝ) * Real.sqrt N ≤
          Real.sqrt N + Real.sqrt ((N : ℝ) - 3 / 5))).trans_eq ?_
      ring
    have hcast :
        ‖∫ x in ((N : ℝ) - 3 / 5)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
          2 * (Real.sqrt N - Real.sqrt ((N : ℝ) - 3 / 5)) + 1 / (2 * Real.sqrt N) := by
      refine (le_trans ?_ hraw).trans le_rfl
      refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
      push_cast; ring
    have hnum : (12 / 19 : ℝ) / Real.sqrt N + 1 / (2 * Real.sqrt N) ≤
        (114 / 100 : ℝ) / Real.sqrt N := by
      rw [show 1 / (2 * Real.sqrt N) = (1 / 2 : ℝ) / Real.sqrt N by ring, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith only [hcast, hdiff_sqrt, hnum]
  refine ⟨hφ, ?_⟩
  rw [add_div]
  exact add_le_add hleft hmid

private lemma caseA_N1_le {t : ℝ} (ht0 : 0 < t) {N M : ℕ} (hN : 4 ≤ N) (hNM : N + 2 ≤ M)
    (hM1_ge : (N : ℝ) + 2 ≤ (M : ℝ) - 1) (ht_A : t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2) :
    ‖oscMode t N M ((N + 1 : ℕ) : ℤ)‖ ≤ (174 / 1000 + 63 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := norm_integral_cutoff_prefix_le (t := t) (by omega : 1 ≤ N) hNM
    ((N + 1 : ℕ) : ℤ) (c := (N : ℝ) + 13 / 20) (by linarith) (by linarith)
  have hL' :
      ‖∫ x in (N : ℝ)..((N : ℝ) + 13 / 20), ((cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x - t * Real.log x))‖ ≤
        (174 / 1000 : ℝ) / Real.sqrt N := by
    refine (le_trans ?_ hL).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
    push_cast; ring
  have hφ : t < 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 13 / 20) := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hq : ((N : ℝ) + 11 / 20) ^ 2 < ((N : ℝ) + 1) * ((N : ℝ) + 13 / 20) := by
      nlinarith only [hN4]
    nlinarith only [hq, ht_A, Real.pi_pos]
  have hR :
      2 * Real.sqrt ((N : ℝ) + 13 / 20) /
          (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 13 / 20) - t) ≤
        (63 / 100 : ℝ) / Real.sqrt N := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hq : 11 / 20 * (N : ℝ) ≤
        ((N : ℝ) + 1) * ((N : ℝ) + 13 / 20) - ((N : ℝ) + 11 / 20) ^ 2 := by linarith
    have hden : 2 * Real.pi * (11 / 20 * (N : ℝ)) ≤
        2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 13 / 20) - t := by
      rw [hcast]; nlinarith only [hq, ht_A, Real.pi_pos]
    have hbase := two_sqrt_div_two_pi_le (a := 13 / 20) (c := 108 / 100) (d := 11 / 20)
      (B := 63 / 100) (den := 11 / 20 * (N : ℝ)) hN_pos (by norm_num) (by norm_num)
      (by linarith only [hN4]) le_rfl (by norm_num)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans hbase
  refine (osc_split_right ht0 (by omega : 1 ≤ N) hNM (k := N + 1) (c := (N : ℝ) + 13 / 20)
    (by linarith) (by linarith) hφ hL' hR).trans_eq ?_
  rw [← add_div]

private lemma caseA_N2_le {t : ℝ} (ht0 : 0 < t) {N M : ℕ} (hN : 4 ≤ N) (hNM : N + 2 ≤ M)
    (hM1_ge : (N : ℝ) + 2 ≤ (M : ℝ) - 1) (ht_A : t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2) :
    ‖oscMode t N M ((N + 2 : ℕ) : ℤ)‖ ≤ (56 / 1000 + 25 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := norm_integral_cutoff_prefix_le (t := t) (by omega : 1 ≤ N) hNM
    ((N + 2 : ℕ) : ℤ) (c := (N : ℝ) + 9 / 20) (by linarith) (by linarith)
  have hL' :
      ‖∫ x in (N : ℝ)..((N : ℝ) + 9 / 20), ((cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * ((N + 2 : ℕ) : ℝ) * x - t * Real.log x))‖ ≤
        (56 / 1000 : ℝ) / Real.sqrt N := by
    refine (le_trans ?_ hL).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
    push_cast; ring
  have hφ : t < 2 * Real.pi * ((N + 2 : ℕ) : ℝ) * ((N : ℝ) + 9 / 20) := by
    have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hq : ((N : ℝ) + 11 / 20) ^ 2 < ((N : ℝ) + 2) * ((N : ℝ) + 9 / 20) := by
      nlinarith only [hN4]
    nlinarith only [hq, ht_A, Real.pi_pos]
  have hR :
      2 * Real.sqrt ((N : ℝ) + 9 / 20) /
          (2 * Real.pi * ((N + 2 : ℕ) : ℝ) * ((N : ℝ) + 9 / 20) - t) ≤
        (25 / 100 : ℝ) / Real.sqrt N := by
    have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    have hq : 27 / 20 * (N : ℝ) ≤
        ((N : ℝ) + 2) * ((N : ℝ) + 9 / 20) - ((N : ℝ) + 11 / 20) ^ 2 := by linarith
    have hden : 2 * Real.pi * (27 / 20 * (N : ℝ)) ≤
        2 * Real.pi * ((N + 2 : ℕ) : ℝ) * ((N : ℝ) + 9 / 20) - t := by
      rw [hcast]; nlinarith only [hq, ht_A, Real.pi_pos]
    have hbase := two_sqrt_div_two_pi_le (a := 9 / 20) (c := 106 / 100) (d := 27 / 20)
      (B := 25 / 100) (den := 27 / 20 * (N : ℝ)) hN_pos (by norm_num) (by norm_num)
      (by linarith only [hN4]) le_rfl (by norm_num)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans hbase
  refine (osc_split_right ht0 (by omega : 1 ≤ N) hNM (k := N + 2) (c := (N : ℝ) + 9 / 20)
    (by linarith) (by linarith) hφ hL' hR).trans_eq ?_
  rw [← add_div]

private lemma caseA_modes_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M)
    (ht_A : t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2) :
    ∑ k ∈ Finset.Icc 1 N,
        ‖oscMode t N M (k : ℤ) -
          universalOscConst t *
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
            ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ +
      ‖oscMode t N M ((N + 1 : ℕ) : ℤ)‖ + ‖oscMode t N M ((N + 2 : ℕ) : ℤ)‖ ≤
      (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) +
        (3606 / 1000 : ℝ) / Real.sqrt (N : ℝ) +
        ∑ k ∈ Finset.Icc 1 N,
          2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * (k : ℝ) * ((M : ℝ) - 1) - t) := by
  have ht0 : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
    have := mul_le_mul_of_nonneg_left hN_hi (by positivity : 0 ≤ 2 * Real.pi)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
  have hM1_ge : (N : ℝ) + 2 ≤ (M : ℝ) - 1 := by
    have h1 : (12996 : ℝ) ≤ M := by nlinarith only [ht, hM_lo]
    have h2 : (N : ℝ) ^ 2 ≤ t := by nlinarith only [ht_ge, Real.pi_gt_three, hN_pos]
    nlinarith only [h1, h2, ht, hM_lo, hN4]
  have hm1 := caseA_m1_le hN hN_hi hNM
  have hN_b := caseA_N_le hN hN_hi hNM
  have hmain := sum_Icc_1_N_diff_le ht hN hN_hi hM_lo hNM (c_m1 := (N : ℝ) + 11 / 20)
    (by linarith) (by linarith) hm1.1 hm1.2 (c_N := (N : ℝ) - 3 / 5) (by linarith) (by linarith)
    hN_b.1 hN_b.2
  have hN1_norm := caseA_N1_le ht0 hN hNM hM1_ge ht_A
  have hN2_norm := caseA_N2_le ht0 hN hNM hM1_ge ht_A
  have hnum : (76 / 100 + 56 / 1000 : ℝ) / Real.sqrt N +
      (54 / 100 + 114 / 100 : ℝ) / Real.sqrt N +
      (174 / 1000 + 63 / 100 : ℝ) / Real.sqrt N +
      (56 / 1000 + 25 / 100 : ℝ) / Real.sqrt N =
      (3606 / 1000 : ℝ) / Real.sqrt N := by ring
  linarith only [hmain, hN1_norm, hN2_norm, hnum]

private lemma caseB_m1_le {t : ℝ} {N M : ℕ} (hN : 4 ≤ N) (hNM : N + 2 ≤ M)
    (ht_B1 : 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 < t) :
    2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 4 / 5) < t ∧
      2 * Real.sqrt ((N : ℝ) + 4 / 5) /
          (t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 4 / 5)) +
        ‖∫ x in ((N : ℝ) + 4 / 5)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp
              (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
        (27 / 100 + 4 / 1000 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hφ : 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 4 / 5) < t := by
    rw [hm1_cast]
    have hq : ((N : ℝ) - 1) * ((N : ℝ) + 4 / 5) < ((N : ℝ) + 11 / 20) ^ 2 := by
      nlinarith only [hN4]
    nlinarith only [hq, ht_B1, Real.pi_pos]
  have hleft :
      2 * Real.sqrt ((N : ℝ) + 4 / 5) /
          (t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 4 / 5)) ≤
        (27 / 100 : ℝ) / Real.sqrt N := by
    have hden : 2 * Real.pi * (13 / 10 * (N : ℝ)) ≤
        t - 2 * Real.pi * ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 4 / 5) := by
      rw [hm1_cast]
      have hq : 13 / 10 * (N : ℝ) ≤
          ((N : ℝ) + 11 / 20) ^ 2 - ((N : ℝ) - 1) * ((N : ℝ) + 4 / 5) := by linarith
      nlinarith only [hq, ht_B1, Real.pi_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (two_sqrt_div_two_pi_le hN_pos (by norm_num) (by norm_num)
        (c := 11 / 10) (d := 13 / 10) (by nlinarith only [hN4]) le_rfl (by norm_num))
  have hmid :
      ‖∫ x in ((N : ℝ) + 4 / 5)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp
            (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
        (4 / 1000 : ℝ) / Real.sqrt N := by
    have hraw := norm_integral_one_sub_cutoff_ge (t := t) (by omega : 1 ≤ N) hNM
      (((N - 1 : ℕ) : ℤ)) (c := (N : ℝ) + 4 / 5) (by linarith) (by linarith)
    have hcast :
        ‖∫ x in ((N : ℝ) + 4 / 5)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp
              (Complex.I * (2 * Real.pi * ((N - 1 : ℕ) : ℂ) * x - t * Real.log x))‖ ≤
          (4 / 1000 : ℝ) / Real.sqrt ((N : ℝ) + 4 / 5) := by
      refine (le_trans ?_ hraw).trans
        (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
      refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
      push_cast; ring
    have hsq : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 4 / 5) := Real.sqrt_le_sqrt (by linarith)
    exact hcast.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hN_pos) hsq)
  refine ⟨hφ, ?_⟩
  rw [add_div]
  exact add_le_add hleft hmid

private lemma caseB_N_le {t : ℝ} {N M : ℕ} (hN : 4 ≤ N) (hNM : N + 2 ≤ M)
    (ht_B1 : 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 < t) :
    2 * Real.pi * (N : ℝ) * ((N : ℝ) + 9 / 20) < t ∧
      2 * Real.sqrt ((N : ℝ) + 9 / 20) / (t - 2 * Real.pi * (N : ℝ) * ((N : ℝ) + 9 / 20)) +
        ‖∫ x in ((N : ℝ) + 9 / 20)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
        (52 / 100 + 106 / 1000 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hφ : 2 * Real.pi * (N : ℝ) * ((N : ℝ) + 9 / 20) < t := by
    have hq : (N : ℝ) * ((N : ℝ) + 9 / 20) < ((N : ℝ) + 11 / 20) ^ 2 := by nlinarith only [hN4]
    nlinarith only [hq, ht_B1, Real.pi_pos]
  have hleft :
      2 * Real.sqrt ((N : ℝ) + 9 / 20) / (t - 2 * Real.pi * (N : ℝ) * ((N : ℝ) + 9 / 20)) ≤
        (52 / 100 : ℝ) / Real.sqrt N := by
    have hden : 2 * Real.pi * (13 / 20 * (N : ℝ)) ≤
        t - 2 * Real.pi * (N : ℝ) * ((N : ℝ) + 9 / 20) := by
      have hq : 13 / 20 * (N : ℝ) ≤
          ((N : ℝ) + 11 / 20) ^ 2 - (N : ℝ) * ((N : ℝ) + 9 / 20) := by linarith
      nlinarith only [hq, ht_B1, Real.pi_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (two_sqrt_div_two_pi_le hN_pos (by norm_num) (by norm_num)
        (c := 106 / 100) (d := 13 / 20) (by nlinarith only [hN4]) le_rfl (by norm_num))
  have hmid :
      ‖∫ x in ((N : ℝ) + 9 / 20)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
        (106 / 1000 : ℝ) / Real.sqrt N := by
    have hraw := norm_integral_one_sub_cutoff_ge (t := t) (by omega : 1 ≤ N) hNM (N : ℤ)
      (c := (N : ℝ) + 9 / 20) (by linarith) (by linarith)
    have hcast :
        ‖∫ x in ((N : ℝ) + 9 / 20)..((N : ℝ) + 1), ((1 - cutoffWindow N M x : ℝ) : ℂ) *
            ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * (N : ℂ) * x - t * Real.log x))‖ ≤
          (106 / 1000 : ℝ) / Real.sqrt ((N : ℝ) + 9 / 20) := by
      refine (le_trans ?_ hraw).trans
        (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
      refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
      push_cast; ring
    have hsq : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 9 / 20) := Real.sqrt_le_sqrt (by linarith)
    exact hcast.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hN_pos) hsq)
  refine ⟨hφ, ?_⟩
  rw [add_div]
  exact add_le_add hleft hmid

private lemma caseB_N1_le {t : ℝ} (ht0 : 0 < t) {N M : ℕ} (hN : 4 ≤ N) (hNM : N + 2 ≤ M)
    (hM1_ge : (N : ℝ) + 2 ≤ (M : ℝ) - 1) (ht_B2 : t < 2 * Real.pi * ((N : ℝ) + 1) ^ 2) :
    ‖oscMode t N M ((N + 1 : ℕ) : ℤ)‖ ≤ (11 / 10 + 54 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL := norm_integral_cutoff_mid_le (t := t) (by omega : 1 ≤ N) hNM
    ((N + 1 : ℕ) : ℤ) (c := (N : ℝ) + 8 / 5) (by linarith) (by linarith)
  have hL' :
      ‖∫ x in (N : ℝ)..((N : ℝ) + 8 / 5), ((cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x - t * Real.log x))‖ ≤
        (11 / 10 : ℝ) / Real.sqrt N := by
    refine (le_trans ?_ hL).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
    push_cast; ring
  have hφ : t < 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 8 / 5) := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hq : ((N : ℝ) + 1) ^ 2 < ((N : ℝ) + 1) * ((N : ℝ) + 8 / 5) := by nlinarith only [hN_pos]
    nlinarith only [hq, ht_B2, Real.pi_pos]
  have hR :
      2 * Real.sqrt ((N : ℝ) + 8 / 5) /
          (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 8 / 5) - t) ≤
        (54 / 100 : ℝ) / Real.sqrt N := by
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hq : 3 / 5 * ((N : ℝ) + 1) ≤
        ((N : ℝ) + 1) * ((N : ℝ) + 8 / 5) - ((N : ℝ) + 1) ^ 2 := by linarith
    have hden : 2 * Real.pi * (3 / 5 * ((N : ℝ) + 1)) ≤
        2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 8 / 5) - t := by
      rw [hcast]; nlinarith only [hq, ht_B2, Real.pi_pos]
    have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
    have hnum : Real.sqrt ((N : ℝ) + 8 / 5) ≤ ((N : ℝ) + 1) / Real.sqrt N := by
      rw [le_div_iff₀ hsq_pos, ← Real.sqrt_mul (by linarith),
        ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hN_pos])
    have hpi_d4 : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have hconst : 1 / (Real.pi * (3 / 5)) ≤ (54 / 100 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hpi_d4]
    calc 2 * Real.sqrt ((N : ℝ) + 8 / 5) /
            (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * ((N : ℝ) + 8 / 5) - t)
        ≤ 2 * (((N : ℝ) + 1) / Real.sqrt N) /
            (2 * Real.pi * (3 / 5 * ((N : ℝ) + 1))) :=
          div_le_div₀ (by positivity) (by linarith only [hnum]) (by positivity) hden
      _ = (1 / (Real.pi * (3 / 5))) / Real.sqrt N := by
          field_simp [hsq_pos.ne', Real.pi_pos.ne', (by linarith : (N : ℝ) + 1 ≠ 0)]
      _ ≤ (54 / 100 : ℝ) / Real.sqrt N :=
          div_le_div_of_nonneg_right hconst (Real.sqrt_nonneg _)
  refine (osc_split_right ht0 (by omega : 1 ≤ N) hNM (k := N + 1) (c := (N : ℝ) + 8 / 5)
    (by linarith) (by linarith) hφ hL' hR).trans_eq ?_
  rw [← add_div]

private lemma caseB_N2_le {t : ℝ} (ht0 : 0 < t) {N M : ℕ} (hN : 4 ≤ N) (hNM : N + 2 ≤ M)
    (hM1_ge : (N : ℝ) + 2 ≤ (M : ℝ) - 1) (ht_B2 : t < 2 * Real.pi * ((N : ℝ) + 1) ^ 2) :
    ‖oscMode t N M ((N + 2 : ℕ) : ℤ)‖ ≤ (138 / 1000 + 58 / 100 : ℝ) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := norm_integral_cutoff_prefix_le (t := t) (by omega : 1 ≤ N) hNM
    ((N + 2 : ℕ) : ℤ) (c := (N : ℝ) + 3 / 5) (by linarith) (by linarith)
  have hL' :
      ‖∫ x in (N : ℝ)..((N : ℝ) + 3 / 5), ((cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi * ((N + 2 : ℕ) : ℝ) * x - t * Real.log x))‖ ≤
        (138 / 1000 : ℝ) / Real.sqrt N := by
    refine (le_trans ?_ hL).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    refine le_of_eq (congrArg norm (intervalIntegral.integral_congr fun x _ => ?_))
    push_cast; ring
  have hφ : t < 2 * Real.pi * ((N + 2 : ℕ) : ℝ) * ((N : ℝ) + 3 / 5) := by
    have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hq : ((N : ℝ) + 1) ^ 2 < ((N : ℝ) + 2) * ((N : ℝ) + 3 / 5) := by nlinarith only [hN4]
    nlinarith only [hq, ht_B2, Real.pi_pos]
  have hR :
      2 * Real.sqrt ((N : ℝ) + 3 / 5) /
          (2 * Real.pi * ((N + 2 : ℕ) : ℝ) * ((N : ℝ) + 3 / 5) - t) ≤
        (58 / 100 : ℝ) / Real.sqrt N := by
    have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    have hq : 3 / 5 * (N : ℝ) ≤
        ((N : ℝ) + 2) * ((N : ℝ) + 3 / 5) - ((N : ℝ) + 1) ^ 2 := by linarith
    have hden : 2 * Real.pi * (3 / 5 * (N : ℝ)) ≤
        2 * Real.pi * ((N + 2 : ℕ) : ℝ) * ((N : ℝ) + 3 / 5) - t := by
      rw [hcast]; nlinarith only [hq, ht_B2, Real.pi_pos]
    have hbase := two_sqrt_div_two_pi_le (a := 3 / 5) (c := 108 / 100) (d := 3 / 5)
      (B := 58 / 100) (den := 3 / 5 * (N : ℝ)) hN_pos (by norm_num) (by norm_num)
      (by linarith only [hN4]) le_rfl (by norm_num)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans hbase
  refine (osc_split_right ht0 (by omega : 1 ≤ N) hNM (k := N + 2) (c := (N : ℝ) + 3 / 5)
    (by linarith) (by linarith) hφ hL' hR).trans_eq ?_
  rw [← add_div]

private lemma caseB_modes_le {t : ℝ} (ht : 114 ≤ t) {N M : ℕ} (hN : 4 ≤ N)
    (hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi)) (hM_lo : t ^ 2 ≤ (M : ℝ)) (hNM : N + 2 ≤ M)
    (ht_B1 : 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 < t)
    (ht_B2 : t < 2 * Real.pi * ((N : ℝ) + 1) ^ 2) :
    ∑ k ∈ Finset.Icc 1 N,
        ‖oscMode t N M (k : ℤ) -
          universalOscConst t *
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (t / (2 * Real.pi)) - 1 : ℝ) : ℂ)) *
            ((k : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ +
      ‖oscMode t N M ((N + 1 : ℕ) : ℤ)‖ + ‖oscMode t N M ((N + 2 : ℕ) : ℤ)‖ ≤
      (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) +
        (3258 / 1000 : ℝ) / Real.sqrt (N : ℝ) +
        ∑ k ∈ Finset.Icc 1 N,
          2 * Real.sqrt ((M : ℝ) - 1) / (2 * Real.pi * (k : ℝ) * ((M : ℝ) - 1) - t) := by
  have ht0 : 0 < t := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1_ge : (N : ℝ) + 2 ≤ (M : ℝ) - 1 := by
    have h1 : (12996 : ℝ) ≤ M := by nlinarith only [ht, hM_lo]
    have h2 : (N : ℝ) ^ 2 ≤ t := by nlinarith only [ht_B1, Real.pi_gt_three, hN_pos]
    nlinarith only [h1, h2, ht, hM_lo, hN4]
  have hm1 := caseB_m1_le hN hNM ht_B1
  have hN_b := caseB_N_le hN hNM ht_B1
  have hmain := sum_Icc_1_N_diff_le ht hN hN_hi hM_lo hNM (c_m1 := (N : ℝ) + 4 / 5)
    (by linarith) (by linarith) hm1.1 hm1.2 (c_N := (N : ℝ) + 9 / 20) (by linarith) (by linarith)
    hN_b.1 hN_b.2
  have hN1_norm := caseB_N1_le ht0 hN hNM hM1_ge ht_B2
  have hN2_norm := caseB_N2_le ht0 hN hNM hM1_ge ht_B2
  have hnum : (27 / 100 + 4 / 1000 : ℝ) / Real.sqrt N +
      (52 / 100 + 106 / 1000 : ℝ) / Real.sqrt N +
      (11 / 10 + 54 / 100 : ℝ) / Real.sqrt N +
      (138 / 1000 + 58 / 100 : ℝ) / Real.sqrt N =
      (3258 / 1000 : ℝ) / Real.sqrt N := by ring
  linarith only [hmain, hN1_norm, hN2_norm, hnum]

/-! ### Exported Approximate Functional Equations -/

/-- Explicit approximate functional equation on the critical line for `114 ≤ t`. -/
theorem approx_func_eq_half_line {t : ℝ} (ht : 114 ≤ t) :
    let N : ℕ := Nat.floor (Real.sqrt (t / (2 * Real.pi)))
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤
      2 * ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ +
      (if t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 then (17 / 4 : ℝ) else (23 / 5 : ℝ)) /
        Real.sqrt (N : ℝ) +
      (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) := by
  intro N
  let M : ℕ := Nat.ceil (t ^ 2)
  have ht0 : 0 < t := by linarith
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hN : 4 ≤ N := by
    refine Nat.le_floor ?_
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    norm_num
    linarith [ht, hpi_hi]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_hi : (N : ℝ) ^ 2 ≤ t / (2 * Real.pi) := by
    have hfl : (N : ℝ) ≤ Real.sqrt (t / (2 * Real.pi)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq := pow_le_pow_left₀ hN_pos.le hfl 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have ht_ge : 2 * Real.pi * (N : ℝ) ^ 2 ≤ t := by
    have := mul_le_mul_of_nonneg_left hN_hi (by positivity : 0 ≤ 2 * Real.pi)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
  have hM_lo : t ^ 2 ≤ (M : ℝ) := Nat.le_ceil (t ^ 2)
  have hNM : N + 2 ≤ M := by
    have hNt : (N : ℝ) + 2 ≤ (M : ℝ) := by
      have h1 : (N : ℝ) ^ 2 ≤ t := by nlinarith only [ht_ge, hpi_lo]
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [show (4 : ℝ) ≤ N by exact_mod_cast hN]
      nlinarith
    exact_mod_cast hNt
  have hem := em6_mode0_right_tails_le ht hN hN_hi hM_lo hNM
  have ht_lt : t < 2 * Real.pi * ((N : ℝ) + 1) ^ 2 := by
    have hfl : Real.sqrt (t / (2 * Real.pi)) < (N : ℝ) + 1 :=
      Nat.lt_floor_add_one (Real.sqrt (t / (2 * Real.pi)))
    have hsq := pow_lt_pow_left₀ hfl (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)] at hsq
    linarith
  split_ifs with hA
  · have hibp := ibp2_tails_caseA_le ht hN hN_hi hM_lo hNM hA
    have htri := zeta_split_triangle ht0 (by omega : 1 ≤ N) hNM hibp.1 hibp.2.1
    have hm := caseA_modes_le ht hN hN_hi hM_lo hNM hA
    have htot : (8 / 100 : ℝ) / Real.sqrt N + (3606 / 1000 : ℝ) / Real.sqrt N +
        (54 / 100 : ℝ) / Real.sqrt N ≤ (17 / 4 : ℝ) / Real.sqrt N := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith only [htri, hem, hm, hibp.2.2, htot]
  · have hB1 : 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 < t := lt_of_not_ge hA
    have hB_le : t ≤ 2 * Real.pi * ((N : ℝ) + 1) ^ 2 := ht_lt.le
    have hibp := ibp2_tails_caseB_le ht hN hN_hi hM_lo hNM hB_le
    have htri := zeta_split_triangle ht0 (by omega : 1 ≤ N) hNM hibp.1 hibp.2.1
    have hm := caseB_modes_le ht hN hN_hi hM_lo hNM hB1 ht_lt
    have htot : (8 / 100 : ℝ) / Real.sqrt N + (3258 / 1000 : ℝ) / Real.sqrt N +
        (118 / 100 : ℝ) / Real.sqrt N ≤ (23 / 5 : ℝ) / Real.sqrt N := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith only [htri, hem, hm, hibp.2.2, htot]

/-- Simplified approximate functional equation for `10^9 ≤ t` with total error `≤ 1 / 2`. -/
theorem approx_func_eq_large {t : ℝ} (ht : (10 : ℝ) ^ 9 ≤ t) :
    let N : ℕ := Nat.floor (Real.sqrt (t / (2 * Real.pi)))
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤
      2 * ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)‖ + 1 / 2 := by
  intro N
  have ht114 : 114 ≤ t := by linarith
  have hbase := approx_func_eq_half_line ht114
  dsimp only at hbase
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hN : 12615 ≤ N := by
    refine Nat.le_floor ?_
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    norm_num
    linarith [ht, hpi_hi]
  have hN_ge : (10000 : ℝ) ≤ N := by exact_mod_cast (by omega : 10000 ≤ N)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hsqrt_N : (100 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_N1 : (100 : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
    hsqrt_N.trans (Real.sqrt_le_sqrt (by linarith))
  have herr1 :
      (if t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 then (17 / 4 : ℝ) else (23 / 5 : ℝ)) /
        Real.sqrt (N : ℝ) ≤ (23 / 5 : ℝ) / 100 := by
    have hif : (if t ≤ 2 * Real.pi * ((N : ℝ) + 11 / 20) ^ 2 then (17 / 4 : ℝ) else (23 / 5 : ℝ)) ≤
        (23 / 5 : ℝ) := by split_ifs <;> norm_num
    exact (div_le_div_of_nonneg_right hif (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_N)
  have herr2 : (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) ≤ 1 / 5 := by
    have hlog_le : Real.log ((N : ℝ) - 1) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_pow : Real.log (N : ℝ) = 4 * Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hN_pos]
      ring
    have hq_pos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hlog_sub := Real.log_le_sub_one_of_pos hq_pos
    have hnum_le : 1 + Real.log ((N : ℝ) - 1) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hden_ge : 3 * Real.sqrt (N : ℝ) ≤ Real.pi * Real.sqrt ((N : ℝ) + 1) :=
      mul_le_mul hpi_gt3.le (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        Real.pi_pos.le
    have hfrac : (1 + Real.log ((N : ℝ) - 1)) / (Real.pi * Real.sqrt ((N : ℝ) + 1)) ≤
        4 * (N : ℝ) ^ (1 / 4 : ℝ) / (3 * Real.sqrt N) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hpow_eq : 4 * (N : ℝ) ^ (1 / 4 : ℝ) / (3 * Real.sqrt N) =
        (4 / 3 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hN_pos.le]
      have h1 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hq_pos.ne']
      rw [← h1]; ring
    have hN_m14 : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (1 / 10 : ℝ) := by
      calc (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (10000 : ℝ) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hN_ge (by norm_num)
        _ = 1 / 10 := by
            rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
    rw [hpow_eq] at hfrac
    linarith [hfrac, hN_m14]
  linarith [hbase, herr1, herr2]

end Hiary
