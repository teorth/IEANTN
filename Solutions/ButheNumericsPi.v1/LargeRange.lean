/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import Mathlib.Tactic
import LogBounds
import LogIntegral
import Stieltjes
import Sieve
import SmallRange

/-!
# Large-range verification on `[100000, 10^7]` solely from `ButheNumerics.v1.eq_6_2`

Uses Büthe's exact Stieltjes identity (6.17) at basepoint `a = 100000` (with `-A(100000) ≤ 109/10`
from `SmallRange.lean`), `Chebyshev.psi_eq_theta_add_sum_theta'`, kernel-certified `θ(u)` for
`u ≤ 3162`, `ButheNumerics.v1.eq_6_2`, and convex trapezoid quadrature of `e^{u/2}/u²` across 200
integer knots to prove `IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x` on `[100000, 10^7]`.
-/

namespace ButheNumericsPiSol

open Real MeasureTheory Set

/-- Shared fixed-point scale `10^5` for both `C_hi` and cumulative integral `acc`. -/
def C_SCALE : ℕ := 100000

/-- Precomputed table of `(scanIco 0 (r + 1) 0 0).2` for `0 ≤ r ≤ 57` (used for `k ∈ [4, 23]`). -/
def smallTheta57 : List ℕ :=
  [0, 0, 6931472, 17917597, 17917597, 34011981, 34011981, 53471087, 53471087, 53471087,
   53471087, 77450045, 77450045, 103099543, 103099543, 103099543, 103099543, 131431682,
   131431682, 160876076, 160876076, 160876076, 160876076, 192231023, 192231023, 192231023,
   192231023, 192231023, 192231023, 225903986, 225903986, 260243865, 260243865, 260243865,
   260243865, 260243865, 260243865, 296353049, 296353049, 296353049, 296353049, 333488774,
   333488774, 371100780, 371100780, 371100780, 371100780, 409602261, 409602261, 409602261,
   409602261, 409602261, 409602261, 449305185, 449305185, 449305185, 449305185, 449305185]

private lemma smallTheta57_check :
    (forceNat primeMask100k fun mask ↦
      (List.range 58).all (fun r ↦ smallTheta57.getD r 0 == (scanIco mask 0 (r + 1) 0 0).2)) = true := by
  decide +kernel

private lemma theta_le_smallTheta57 {r : ℕ} (hr : r ≤ 57) :
    Chebyshev.theta (r : ℝ) ≤ (smallTheta57.getD r 0 : ℝ) / (LOG_SCALE : ℝ) := by
  have hmem : r ∈ List.range 58 := List.mem_range.mpr (by omega)
  have hchk := smallTheta57_check
  rw [forceNat_eq] at hchk
  have heq : smallTheta57.getD r 0 = (scanIco primeMask100k 0 (r + 1) 0 0).2 := by
    have h := List.all_eq_true.mp hchk r hmem
    exact beq_iff_eq.mp h
  rw [heq, theta_nat_eq_sum_Ico r]
  have hsc := (scanIco_spec 0 (r + 1) 0 0 (by omega)).2
  simp only [Nat.cast_zero, zero_div, zero_add] at hsc
  exact hsc

/-- Linear upward scan for integer `k`-th root (call-by-value). -/
def findRoot (n k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r =>
      forceNat r fun r ↦
      match Nat.ble ((r + 1) ^ k) n with
      | true => findRoot n k fuel (r + 1)
      | false => r

/-- Sums certified upper bounds for `θ(t1^{1/k})` over `k ∈ ks`, checking `t1 < (r + 1)^k`. -/
def sumHigherThetaList (t1 : ℕ) : List ℕ → ℕ → Option ℕ
  | [], acc => some acc
  | k :: ks, acc =>
      forceNat acc fun acc ↦
      forceNat (findRoot t1 k 60 0) fun r ↦
      if Nat.ble (t1 + 1) ((r + 1) ^ k) && Nat.ble r 57 && Nat.ble 1 k then
        sumHigherThetaList t1 ks (acc + smallTheta57.getD r 0)
      else none

/-- `√x / log x` is increasing on `[8, ∞)`. -/
private lemma sqrt_div_log_mono {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    Real.sqrt a / Real.log a ≤ Real.sqrt b / Real.log b := by
  have hf : ∀ x ∈ Icc a b, HasDerivAt (fun t : ℝ ↦ Real.sqrt t / Real.log t)
      ((Real.log x - 2) / (2 * Real.sqrt x * Real.log x ^ 2)) x := by
    intro x hx
    have hx8 : 8 ≤ x := le_trans ha hx.1
    have hx0 : 0 < x := by linarith
    have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hd := (Real.hasDerivAt_sqrt hx0.ne').div (Real.hasDerivAt_log hx0.ne') hl0.ne'
    refine hd.congr_deriv ?_
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    field_simp [hx0.ne', hs0.ne', hl0.ne']
    nlinarith [hsq]
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sqrt t / Real.log t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hf x hxm).deriv]
      have hx8 : 8 ≤ x := le_trans ha hxm.1
      have he2 : Real.exp 2 ≤ 8 := by
        have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hlog2 : 2 ≤ Real.log x := by
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) (by linarith)
      have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hl0 : 0 < Real.log x := by linarith
      exact div_nonneg (by linarith) (by positivity)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- If `n < (r + 1)^k` and `0 ≤ t ≤ n`, then `θ(t^{1/k}) ≤ θ(r)`. -/
private lemma theta_rpow_le_of_lt_pow {t : ℝ} {n r k : ℕ} (ht0 : 0 ≤ t) (htn : t ≤ (n : ℝ))
    (hk : 1 ≤ k) (hlt : n < (r + 1) ^ k) :
    Chebyshev.theta (t ^ (1 / (k : ℝ))) ≤ Chebyshev.theta (r : ℝ) := by
  have hlt_r : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_lt : t ^ (1 / (k : ℝ)) < ((r + 1 : ℕ) : ℝ) := by
    have hr1_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (t ^ (1 / (k : ℝ))) ^ k = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ hr1_nn hge k
    linarith
  unfold Chebyshev.theta
  have hfl : Nat.floor (t ^ (1 / (k : ℝ))) ≤ r := by
    have hlt' : Nat.floor (t ^ (1 / (k : ℝ))) < r + 1 :=
      (Nat.floor_lt (Real.rpow_nonneg ht0 _)).mpr (by simpa using ht_lt)
    omega
  rw [Nat.floor_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfl))
    (fun p hp _ ↦ Real.log_nonneg (by
      have := (Finset.mem_filter.mp hp).2.two_le; exact_mod_cast (by omega : 1 ≤ p)))

private lemma sumHigherThetaList_sound {t : ℝ} {t1 acc out : ℕ} {ks : List ℕ}
    (ht0 : 0 ≤ t) (htt1 : t ≤ (t1 : ℝ))
    (hres : sumHigherThetaList t1 ks acc = some out) :
    (acc : ℝ) / (LOG_SCALE : ℝ) +
      (ks.map (fun (k : ℕ) ↦ Chebyshev.theta (t ^ (1 / (k : ℝ))))).sum ≤
      (out : ℝ) / (LOG_SCALE : ℝ) := by
  induction ks generalizing acc with
  | nil =>
    simp only [sumHigherThetaList, Option.some.injEq] at hres
    subst hres
    simp
  | cons k ks ih =>
    unfold sumHigherThetaList at hres
    simp only [forceNat_eq] at hres
    split_ifs at hres with hcond
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
    rcases hcond with ⟨⟨hlt, hr57⟩, hk1⟩
    have hrec := ih hres
    have hth := (theta_rpow_le_of_lt_pow ht0 htt1 hk1 (by omega)).trans (theta_le_smallTheta57 hr57)
    rw [List.map_cons, List.sum_cons]
    have hcast : ((acc + smallTheta57.getD (findRoot t1 k 60 0) 0 : ℕ) : ℝ) / (LOG_SCALE : ℝ) =
        (acc : ℝ) / (LOG_SCALE : ℝ) + (smallTheta57.getD (findRoot t1 k 60 0) 0 : ℝ) / (LOG_SCALE : ℝ) := by
      push_cast; ring
    linarith

private lemma sum_Icc_4_23_eq_list_sum (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (4 : ℕ) 23, f k = ((List.range' 4 20).map f).sum := by
  have h1 : Finset.Icc (4 : ℕ) 23 = (List.range' 4 20).toFinset := by decide
  rw [h1, List.sum_toFinset _ (List.nodup_range')]

/-- Tail-recursive call-by-value verifier for `[100000, 10^7]` across integer knots. -/
def checkLargeStepsAux (mask : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ)
  | t0, acc, _, _, _, _, [] => some (t0, acc)
  | t0, acc, cur2, th2, cur3, th3, t1 :: rest =>
      forceNat t0 fun t0 ↦
      forceNat acc fun acc ↦
      forceNat cur2 fun cur2 ↦
      forceNat th2 fun th2 ↦
      forceNat cur3 fun cur3 ↦
      forceNat th3 fun th3 ↦
      forceNat (logLoNat t0) fun la ↦
      forceNat (logLoNat t1) fun lb ↦
      forceNat (sqrtLoNat t0) fun s0Lo ↦
      forceNat (logHiNat t0) fun L0 ↦
      forceNat (logHiNat t1) fun L1 ↦
      if Nat.ble 100000 t0 && Nat.ble (t0 + 1) t1 && Nat.ble t1 10000000 &&
         Nat.ble 1 la && Nat.ble 1 lb && Nat.ble 1 s0Lo && Nat.ble la L1 then
        forceNat (isqrtFast t1) fun r2 ↦
        forceNat (findRoot t1 3 220 cur3) fun r3 ↦
        if Nat.ble cur2 r2 && Nat.ble r2 3162 && Nat.ble cur3 r3 &&
           Nat.ble r3 215 && Nat.ble (t1 + 1) ((r3 + 1) ^ 3) then
          forceNat (scanIco mask (cur2 + 1) (r2 - cur2) 0 th2).2 fun th2' ↦
          forceNat (scanIco mask (cur3 + 1) (r3 - cur3) 0 th3).2 fun th3' ↦
          match sumHigherThetaList t1 (List.range' 4 20) 0 with
          | none => none
          | some p4 =>
              forceNat (th2' + th3' + p4) fun P ↦
              forceNat ((P * SQRT_SCALE * C_SCALE + s0Lo * LOG_SCALE - 1) / (s0Lo * LOG_SCALE)) fun M_hi ↦
              forceNat (81000 + M_hi) fun C_hi ↦
              forceNat (L1 - la) fun du ↦
              forceNat (sqrtHiNat t0) fun sa ↦
              forceNat (sqrtHiNat t1) fun sb ↦
              forceNat (C_hi * du * LOG_SCALE * (sa * lb * lb + sb * la * la)) fun num ↦
              forceNat (2 * SQRT_SCALE * la * la * lb * lb) fun den ↦
              forceNat ((num + den - 1) / den) fun stepI ↦
              forceNat (acc + stepI) fun acc' ↦
              let S := LOG_SCALE
              forceNat (195000 * L1 * L1 + 390000 * S * L1 + 1950000 * S * S) fun brackNum ↦
              if Nat.ble (C_hi * L1 * L1 + 1) brackNum &&
                 Nat.ble (acc' * SQRT_SCALE * L0 * L1 * L1) (s0Lo * S * (brackNum - C_hi * L1 * L1)) then
                checkLargeStepsAux mask t1 acc' r2 th2' r3 th3' rest
              else none
        else none
      else none

def checkLargeSteps (t0 acc cur2 th2 cur3 th3 : ℕ) (ks : List ℕ) : Option (ℕ × ℕ) :=
  forceNat primeMask100k fun mask ↦
  checkLargeStepsAux mask t0 acc cur2 th2 cur3 th3 ks

/-- Soundness of `checkLargeSteps` given `ButheNumerics.v1.eq_6_2`. -/
theorem checkLargeSteps_sound (h62 : ButheNumerics.v1.eq_6_2)
    {t0 acc cur2 th2 cur3 th3 tEnd accEnd : ℕ} {ks : List ℕ}
    (hres : checkLargeSteps t0 acc cur2 th2 cur3 th3 ks = some (tEnd, accEnd))
    (ht0_lo : 100000 ≤ t0) (ht0_hi : t0 ≤ 10000000)
    (hacc : (IEANTN.li 100000 - IEANTN.primeCounting 100000 -
              (100000 - Chebyshev.theta 100000) / Real.log 100000) +
            ∫ t in (100000 : ℝ)..(t0 : ℝ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2) ≤
            (acc : ℝ) / (C_SCALE : ℝ))
    (hth2 : Chebyshev.theta (cur2 : ℝ) ≤ (th2 : ℝ) / (LOG_SCALE : ℝ)) (hcur2 : cur2 ≤ 3162)
    (hth3 : Chebyshev.theta (cur3 : ℝ) ≤ (th3 : ℝ) / (LOG_SCALE : ℝ)) (hcur3 : cur3 ≤ 215) :
    t0 ≤ tEnd ∧
    (t0 < tEnd → ∀ x : ℝ, (t0 : ℝ) ≤ x → x ≤ (tEnd : ℝ) →
      IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x) := by
  unfold checkLargeSteps at hres
  rw [forceNat_eq] at hres
  induction ks generalizing t0 acc cur2 th2 cur3 th3 with
  | nil =>
    simp only [checkLargeStepsAux, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
  | cons t1 rest ih =>
    unfold checkLargeStepsAux at hres
    simp only [forceNat_eq] at hres
    split_ifs at hres with hcond1 hcond2
    cases hp4 : sumHigherThetaList t1 (List.range' 4 20) 0 with
    | none => rw [hp4] at hres; simp at hres
    | some p4 =>
      rw [hp4] at hres
      dsimp only at hres
      split_ifs at hres with hcond3
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond1 hcond2 hcond3
      rcases hcond1 with ⟨⟨⟨⟨⟨⟨_, ht01_le⟩, ht1_hi⟩, hla0_le⟩, hlb0_le⟩, hs0_le⟩, hdu_le⟩
      have ht01 : t0 < t1 := by omega
      have hla0 : 0 < logLoNat t0 := by omega
      have hlb0 : 0 < logLoNat t1 := by omega
      have hs0_pos : 0 < sqrtLoNat t0 := by omega
      rcases hcond2 with ⟨⟨⟨⟨hc2_le, hr2_le⟩, hc3_le⟩, hr3_le⟩, hr3_pow_le⟩
      have hr3_pow : t1 < (findRoot t1 3 220 cur3 + 1) ^ 3 := by omega
      rcases hcond3 with ⟨hbrack_le, hmain_nat⟩
      set r2 := isqrtFast t1
      set r3 := findRoot t1 3 220 cur3
      generalize hth2'_eq : (scanIco primeMask100k (cur2 + 1) (r2 - cur2) 0 th2).2 = th2' at hres hbrack_le hmain_nat
      generalize hth3'_eq : (scanIco primeMask100k (cur3 + 1) (r3 - cur3) 0 th3).2 = th3' at hres hbrack_le hmain_nat
      have hth2' : Chebyshev.theta (r2 : ℝ) ≤ (th2' : ℝ) / (LOG_SCALE : ℝ) := by
        have hsc := (scanIco_spec (cur2 + 1) (r2 - cur2) 0 th2 (by omega)).2
        have hadd : cur2 + 1 + (r2 - cur2) = r2 + 1 := by omega
        rw [hadd, hth2'_eq] at hsc
        rw [theta_nat_add_Ico hc2_le]
        linarith
      have hth3' : Chebyshev.theta (r3 : ℝ) ≤ (th3' : ℝ) / (LOG_SCALE : ℝ) := by
        have hsc := (scanIco_spec (cur3 + 1) (r3 - cur3) 0 th3 (by omega)).2
        have hadd : cur3 + 1 + (r3 - cur3) = r3 + 1 := by omega
        rw [hadd, hth3'_eq] at hsc
        rw [theta_nat_add_Ico hc3_le]
        linarith
      clear hth2'_eq hth3'_eq
      set P := th2' + th3' + p4
      set s0Lo := sqrtLoNat t0
      set M_hi := (P * SQRT_SCALE * C_SCALE + s0Lo * LOG_SCALE - 1) / (s0Lo * LOG_SCALE)
      set C_hi := 81000 + M_hi
      set la := logLoNat t0
      set lb := logLoNat t1
      set du := logHiNat t1 - la
      set sa := sqrtHiNat t0
      set sb := sqrtHiNat t1
      set num := C_hi * du * LOG_SCALE * (sa * lb * lb + sb * la * la)
      set den := 2 * SQRT_SCALE * la * la * lb * lb
      set stepI := (num + den - 1) / den
      set acc' := acc + stepI
      have hbrack_strict : C_hi * logHiNat t1 * logHiNat t1 <
          195000 * logHiNat t1 * logHiNat t1 + 390000 * LOG_SCALE * logHiNat t1 +
          1950000 * LOG_SCALE * LOG_SCALE := by omega
      have hS_pos : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
      have hSQ_pos : (0 : ℝ) < (SQRT_SCALE : ℝ) := by norm_num [SQRT_SCALE]
      have hC_pos : (0 : ℝ) < (C_SCALE : ℝ) := by norm_num [C_SCALE]
      -- Step 1: Uniform bound (t - θ(t)) / √t ≤ C_hi / C_SCALE for all t ∈ [t0, t1].
      have hC_bound : ∀ t : ℝ, (t0 : ℝ) ≤ t → t ≤ (t1 : ℝ) →
          (t - Chebyshev.theta t) / Real.sqrt t ≤ (C_hi : ℝ) / (C_SCALE : ℝ) := by
        intro t htt0 htt1
        have ht100 : (100 : ℝ) ≤ t := by
          have : (100000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_lo
          linarith
        have ht5e10 : t ≤ 5 * 10 ^ (10 : ℕ) := by
          have : (t1 : ℝ) ≤ (10000000 : ℝ) := by exact_mod_cast ht1_hi
          norm_num; linarith
        have heq62 := (h62 t ht100 ht5e10).2
        have ht2 : (2 : ℝ) ≤ t := by linarith
        have ht7 : t ≤ 10 ^ (7 : ℕ) := by
          have : (t1 : ℝ) ≤ (10000000 : ℝ) := by exact_mod_cast ht1_hi
          norm_num; linarith
        have hps := psi_sub_theta_eq_sum ht2 ht7
        -- Split Finset.Icc 2 23 into 2, 3, and Icc 4 23.
        have hIcc : Finset.Icc (2 : ℕ) 23 = insert 2 (insert 3 (Finset.Icc (4 : ℕ) 23)) := by decide
        have hsum_split : ∑ k ∈ Finset.Icc (2 : ℕ) 23, Chebyshev.theta (t ^ (1 / (k : ℝ))) =
            Chebyshev.theta (t ^ (1 / (2 : ℝ))) + Chebyshev.theta (t ^ (1 / (3 : ℝ))) +
            ∑ k ∈ Finset.Icc (4 : ℕ) 23, Chebyshev.theta (t ^ (1 / (k : ℝ))) := by
          rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
          push_cast; ring
        have hr2_pow : t1 < (r2 + 1) ^ 2 := by
          have h := (isqrtFast_spec (x := t1) (by omega)).2
          simpa [r2, sq] using h
        have h2_le : Chebyshev.theta (t ^ (1 / (2 : ℝ))) ≤ (th2' : ℝ) / (LOG_SCALE : ℝ) := by
          have := theta_rpow_le_of_lt_pow (by linarith) htt1 (by norm_num : 1 ≤ 2) hr2_pow
          norm_num at this ⊢; linarith
        have h3_le : Chebyshev.theta (t ^ (1 / (3 : ℝ))) ≤ (th3' : ℝ) / (LOG_SCALE : ℝ) := by
          have := theta_rpow_le_of_lt_pow (by linarith) htt1 (by norm_num : 1 ≤ 3) hr3_pow
          norm_num at this ⊢; linarith
        have h4_le : ∑ k ∈ Finset.Icc (4 : ℕ) 23, Chebyshev.theta (t ^ (1 / (k : ℝ))) ≤
            (p4 : ℝ) / (LOG_SCALE : ℝ) := by
          rw [sum_Icc_4_23_eq_list_sum]
          have h := sumHigherThetaList_sound (by linarith) htt1 hp4
          simpa using h
        have hP_le : Chebyshev.psi t - Chebyshev.theta t ≤ (P : ℝ) / (LOG_SCALE : ℝ) := by
          have hP_cast : (P : ℝ) / (LOG_SCALE : ℝ) =
              (th2' : ℝ) / (LOG_SCALE : ℝ) + (th3' : ℝ) / (LOG_SCALE : ℝ) + (p4 : ℝ) / (LOG_SCALE : ℝ) := by
            dsimp [P]; push_cast; ring
          linarith
        have hs0_le : (s0Lo : ℝ) / (SQRT_SCALE : ℝ) ≤ Real.sqrt t :=
          (sqrtLoNat_le (n := t0) (by omega)).trans (Real.sqrt_le_sqrt htt0)
        have hs0_r : (0 : ℝ) < (s0Lo : ℝ) := Nat.cast_pos.mpr hs0_pos
        have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
        have hM_le : (Chebyshev.psi t - Chebyshev.theta t) / Real.sqrt t ≤
            (M_hi : ℝ) / (C_SCALE : ℝ) := by
          have h1 : (Chebyshev.psi t - Chebyshev.theta t) / Real.sqrt t ≤
              ((P : ℝ) / (LOG_SCALE : ℝ)) / ((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) := by
            calc (Chebyshev.psi t - Chebyshev.theta t) / Real.sqrt t
                ≤ ((P : ℝ) / (LOG_SCALE : ℝ)) / Real.sqrt t :=
                  div_le_div_of_nonneg_right hP_le hsqrt_pos.le
              _ ≤ ((P : ℝ) / (LOG_SCALE : ℝ)) / ((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (div_pos hs0_r hSQ_pos) hs0_le
          have hden_pos : 0 < s0Lo * LOG_SCALE := Nat.mul_pos hs0_pos (by norm_num [LOG_SCALE])
          have hceil := real_div_le_nat_ceil (P * SQRT_SCALE * C_SCALE) (s0Lo * LOG_SCALE) hden_pos
          have halg : ((P : ℝ) / (LOG_SCALE : ℝ)) / ((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) =
              (((P * SQRT_SCALE * C_SCALE : ℕ) : ℝ) / ((s0Lo * LOG_SCALE : ℕ) : ℝ)) / (C_SCALE : ℝ) := by
            push_cast; field_simp [hS_pos.ne', hs0_r.ne', hSQ_pos.ne', hC_pos.ne']
          have h2 : (((P * SQRT_SCALE * C_SCALE : ℕ) : ℝ) / ((s0Lo * LOG_SCALE : ℕ) : ℝ)) / (C_SCALE : ℝ) ≤
              (M_hi : ℝ) / (C_SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by simpa [M_hi] using hceil) hC_pos.le
          linarith
        have hsplit_r : (t - Chebyshev.theta t) / Real.sqrt t =
            (t - Chebyshev.psi t) / Real.sqrt t + (Chebyshev.psi t - Chebyshev.theta t) / Real.sqrt t := by
          ring
        have hC_cast : (C_hi : ℝ) / (C_SCALE : ℝ) = 0.81 + (M_hi : ℝ) / (C_SCALE : ℝ) := by
          dsimp [C_hi]; norm_num [C_SCALE]; ring
        linarith
      -- Step 2: Upper bound on integral ∫_{t0}^{x} (t - θ(t)) / (t log² t) ≤ stepI / C_SCALE for all x ∈ [t0, t1].
      have hstep_int : ∀ x : ℝ, (t0 : ℝ) ≤ x → x ≤ (t1 : ℝ) →
          ∫ t in (t0 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) ≤
            (stepI : ℝ) / (C_SCALE : ℝ) := by
        intro x hxt0 hxt1
        have ht0_2 : (2 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ t0)
        have hx_2 : (2 : ℝ) ≤ x := le_trans ht0_2 hxt0
        have ht1_2 : (2 : ℝ) ≤ (t1 : ℝ) := le_trans hx_2 hxt1
        have hdom : ∫ t in (t0 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) ≤
            ∫ t in (t0 : ℝ)..x, ((C_hi : ℝ) / (C_SCALE : ℝ)) * (1 / (Real.sqrt t * Real.log t ^ 2)) := by
          refine intervalIntegral.integral_mono_on hxt0
            (intervalIntegrable_subThetaKernel ht0_2 hx_2)
            ((intervalIntegrable_inv_sqrt_log_sq (by linarith) (by linarith)).const_mul _)
            fun t ht ↦ ?_
          have ht0_pos : 0 < t := by linarith [ht.1]
          have hrewrite : (t - Chebyshev.theta t) / (t * Real.log t ^ 2) =
              ((t - Chebyshev.theta t) / Real.sqrt t) * (1 / (Real.sqrt t * Real.log t ^ 2)) := by
            have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0_pos).ne'
            have hl : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
            field_simp [hs, hl, ht0_pos.ne']
            rw [Real.sq_sqrt ht0_pos.le]
            ring
          rw [hrewrite]
          exact mul_le_mul_of_nonneg_right (hC_bound t ht.1 (le_trans ht.2 hxt1)) (by positivity)
        have hext : ∫ t in (t0 : ℝ)..x, 1 / (Real.sqrt t * Real.log t ^ 2) ≤
            ∫ t in (t0 : ℝ)..(t1 : ℝ), 1 / (Real.sqrt t * Real.log t ^ 2) := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_inv_sqrt_log_sq (by linarith : 1 < (t0 : ℝ)) (by linarith : 1 < x))
            (intervalIntegrable_inv_sqrt_log_sq (by linarith : 1 < x) (by linarith : 1 < (t1 : ℝ)))
          have hnn : 0 ≤ ∫ t in x..(t1 : ℝ), 1 / (Real.sqrt t * Real.log t ^ 2) :=
            intervalIntegral.integral_nonneg hxt1 fun t ht ↦ by positivity
          linarith
        rw [intervalIntegral.integral_const_mul] at hdom
        have htrap := integral_inv_sqrt_log_sq_le_trapezoid (by linarith : 1 < (t0 : ℝ))
          (by exact_mod_cast ht01.le : (t0 : ℝ) ≤ (t1 : ℝ))
        -- Bound trapezoid expression using integer log/sqrt brackets.
        have hla_r : (0 : ℝ) < (la : ℝ) := Nat.cast_pos.mpr hla0
        have hlb_r : (0 : ℝ) < (lb : ℝ) := Nat.cast_pos.mpr hlb0
        have hlog0 := (log_bounds_of_pos (by omega : 1 ≤ t0) (by omega)).1
        have hlog1_lo := (log_bounds_of_pos (by omega : 1 ≤ t1) (by omega)).1
        have hlog1_hi := (log_bounds_of_pos (by omega : 1 ≤ t1) (by omega)).2
        have hdu_r : Real.log (t1 : ℝ) - Real.log (t0 : ℝ) ≤ (du : ℝ) / (LOG_SCALE : ℝ) := by
          have hcast : (du : ℝ) = (logHiNat t1 : ℝ) - (la : ℝ) := Nat.cast_sub hdu_le
          rw [hcast, sub_div]
          linarith
        have hterm0 : Real.sqrt (t0 : ℝ) / Real.log (t0 : ℝ) ^ 2 ≤
            ((sa : ℝ) / (SQRT_SCALE : ℝ)) / ((la : ℝ) / (LOG_SCALE : ℝ)) ^ 2 := by
          have h1 : Real.sqrt (t0 : ℝ) ≤ (sa : ℝ) / (SQRT_SCALE : ℝ) := le_sqrtHiNat (by omega)
          have h2 : ((la : ℝ) / (LOG_SCALE : ℝ)) ^ 2 ≤ Real.log (t0 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hlog0 2
          calc Real.sqrt (t0 : ℝ) / Real.log (t0 : ℝ) ^ 2
              ≤ ((sa : ℝ) / (SQRT_SCALE : ℝ)) / Real.log (t0 : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ ((sa : ℝ) / (SQRT_SCALE : ℝ)) / ((la : ℝ) / (LOG_SCALE : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) hSQ_pos.le)
                  (pow_pos (div_pos hla_r hS_pos) 2) h2
        have hterm1 : Real.sqrt (t1 : ℝ) / Real.log (t1 : ℝ) ^ 2 ≤
            ((sb : ℝ) / (SQRT_SCALE : ℝ)) / ((lb : ℝ) / (LOG_SCALE : ℝ)) ^ 2 := by
          have h1 : Real.sqrt (t1 : ℝ) ≤ (sb : ℝ) / (SQRT_SCALE : ℝ) := le_sqrtHiNat (by omega)
          have h2 : ((lb : ℝ) / (LOG_SCALE : ℝ)) ^ 2 ≤ Real.log (t1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hlog1_lo 2
          calc Real.sqrt (t1 : ℝ) / Real.log (t1 : ℝ) ^ 2
              ≤ ((sb : ℝ) / (SQRT_SCALE : ℝ)) / Real.log (t1 : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ ((sb : ℝ) / (SQRT_SCALE : ℝ)) / ((lb : ℝ) / (LOG_SCALE : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) hSQ_pos.le)
                  (pow_pos (div_pos hlb_r hS_pos) 2) h2
        have hlog_diff_nn : 0 ≤ Real.log (t1 : ℝ) - Real.log (t0 : ℝ) := by
          have := Real.log_le_log (by linarith : (0 : ℝ) < (t0 : ℝ))
            (by exact_mod_cast ht01.le : (t0 : ℝ) ≤ (t1 : ℝ))
          linarith
        have htrap_rat : (Real.log (t1 : ℝ) - Real.log (t0 : ℝ)) / 2 *
            (Real.sqrt (t0 : ℝ) / Real.log (t0 : ℝ) ^ 2 + Real.sqrt (t1 : ℝ) / Real.log (t1 : ℝ) ^ 2) ≤
            ((du : ℝ) / (LOG_SCALE : ℝ)) / 2 *
            (((sa : ℝ) / (SQRT_SCALE : ℝ)) / ((la : ℝ) / (LOG_SCALE : ℝ)) ^ 2 +
             ((sb : ℝ) / (SQRT_SCALE : ℝ)) / ((lb : ℝ) / (LOG_SCALE : ℝ)) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hdu_r (by norm_num)) (by linarith)
            (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
              (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
            (div_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) (by norm_num))
        have hden_pos : 0 < den := by
          dsimp [den]
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
            (by norm_num [SQRT_SCALE])) hla0) hla0) hlb0) hlb0
        have hceil := real_div_le_nat_ceil num den hden_pos
        have halg : ((C_hi : ℝ) / (C_SCALE : ℝ)) *
            (((du : ℝ) / (LOG_SCALE : ℝ)) / 2 *
             (((sa : ℝ) / (SQRT_SCALE : ℝ)) / ((la : ℝ) / (LOG_SCALE : ℝ)) ^ 2 +
              ((sb : ℝ) / (SQRT_SCALE : ℝ)) / ((lb : ℝ) / (LOG_SCALE : ℝ)) ^ 2)) =
            ((num : ℝ) / (den : ℝ)) / (C_SCALE : ℝ) := by
          dsimp [num, den]
          push_cast
          field_simp [hC_pos.ne', hS_pos.ne', hSQ_pos.ne', hla_r.ne', hlb_r.ne']
        have hstep_r : ((num : ℝ) / (den : ℝ)) / (C_SCALE : ℝ) ≤ (stepI : ℝ) / (C_SCALE : ℝ) :=
          div_le_div_of_nonneg_right (by simpa [stepI] using hceil) hC_pos.le
        have hC_nn : 0 ≤ (C_hi : ℝ) / (C_SCALE : ℝ) := div_nonneg (Nat.cast_nonneg _) hC_pos.le
        have hmul1 : ((C_hi : ℝ) / (C_SCALE : ℝ)) * ∫ t in (t0 : ℝ)..x, 1 / (Real.sqrt t * Real.log t ^ 2) ≤
            ((C_hi : ℝ) / (C_SCALE : ℝ)) *
            (((du : ℝ) / (LOG_SCALE : ℝ)) / 2 *
             (((sa : ℝ) / (SQRT_SCALE : ℝ)) / ((la : ℝ) / (LOG_SCALE : ℝ)) ^ 2 +
              ((sb : ℝ) / (SQRT_SCALE : ℝ)) / ((lb : ℝ) / (LOG_SCALE : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_trans hext (le_trans htrap htrap_rat)) hC_nn
        linarith
      -- Step 3: Prove target bound on [t0, t1] using buthe_eq_6_17 and hmain_nat.
      have hcov : ∀ x : ℝ, (t0 : ℝ) ≤ x → x ≤ (t1 : ℝ) →
          IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x := by
        intro x hxt0 hxt1
        have h100_le_t0 : (100000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_lo
        have h100_le_x : (100000 : ℝ) ≤ x := le_trans h100_le_t0 hxt0
        have h617 := buthe_eq_6_17 (by norm_num : (2 : ℝ) ≤ 100000) h100_le_x
        have hint_split : ∫ t in (100000 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) =
            (∫ t in (100000 : ℝ)..(t0 : ℝ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2)) +
            ∫ t in (t0 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_subThetaKernel (by norm_num) (by linarith))
            (intervalIntegrable_subThetaKernel (by linarith) (by linarith))).symm
        have hacc_x : (IEANTN.li 100000 - IEANTN.primeCounting 100000 -
              (100000 - Chebyshev.theta 100000) / Real.log 100000) +
            ∫ t in (100000 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) ≤
            (acc' : ℝ) / (C_SCALE : ℝ) := by
          have hcast : (acc' : ℝ) / (C_SCALE : ℝ) = (acc : ℝ) / (C_SCALE : ℝ) + (stepI : ℝ) / (C_SCALE : ℝ) := by
            dsimp [acc']; push_cast; ring
          linarith [hstep_int x hxt0 hxt1]
        have hx_log_pos : 0 < Real.log x := Real.log_pos (by linarith)
        have hterm_x : (x - Chebyshev.theta x) / Real.log x ≤
            ((C_hi : ℝ) / (C_SCALE : ℝ)) * (Real.sqrt x / Real.log x) := by
          have hcx := hC_bound x hxt0 hxt1
          have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
          have h1 : x - Chebyshev.theta x ≤ ((C_hi : ℝ) / (C_SCALE : ℝ)) * Real.sqrt x :=
            (div_le_iff₀ hsqrt_pos).mp hcx
          calc (x - Chebyshev.theta x) / Real.log x
              ≤ (((C_hi : ℝ) / (C_SCALE : ℝ)) * Real.sqrt x) / Real.log x :=
                div_le_div_of_nonneg_right h1 hx_log_pos.le
            _ = ((C_hi : ℝ) / (C_SCALE : ℝ)) * (Real.sqrt x / Real.log x) := by ring
        -- Now prove (acc' / C_SCALE) ≤ (√x / log x) * (1.95 + 3.9/log x + 19.5/log^2 x - C_hi / C_SCALE).
        set L0 := logHiNat t0
        set L1 := logHiNat t1
        have hL0_le : Real.log (t0 : ℝ) ≤ (L0 : ℝ) / (LOG_SCALE : ℝ) :=
          (log_bounds_of_pos (by omega : 1 ≤ t0) (by omega)).2
        have hL1_le : Real.log x ≤ (L1 : ℝ) / (LOG_SCALE : ℝ) :=
          (Real.log_le_log (by linarith) hxt1).trans (log_bounds_of_pos (by omega : 1 ≤ t1) (by omega)).2
        have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by
          have : 0 < (L0 : ℝ) / (LOG_SCALE : ℝ) := lt_of_lt_of_le (Real.log_pos (by linarith)) hL0_le
          exact (div_pos_iff_of_pos_right hS_pos).mp this
        have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by
          have : 0 < (L1 : ℝ) / (LOG_SCALE : ℝ) := lt_of_lt_of_le hx_log_pos hL1_le
          exact (div_pos_iff_of_pos_right hS_pos).mp this
        have hfac_ge : ((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) / ((L0 : ℝ) / (LOG_SCALE : ℝ)) ≤
            Real.sqrt x / Real.log x := by
          have hm := sqrt_div_log_mono (by linarith : (8 : ℝ) ≤ (t0 : ℝ)) hxt0
          have hs0 := sqrtLoNat_le (n := t0) (by omega)
          have h1 : ((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) / ((L0 : ℝ) / (LOG_SCALE : ℝ)) ≤
              Real.sqrt (t0 : ℝ) / Real.log (t0 : ℝ) := by
            calc ((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) / ((L0 : ℝ) / (LOG_SCALE : ℝ))
                ≤ Real.sqrt (t0 : ℝ) / ((L0 : ℝ) / (LOG_SCALE : ℝ)) :=
                  div_le_div_of_nonneg_right hs0 (div_pos hL0_pos hS_pos).le
              _ ≤ Real.sqrt (t0 : ℝ) / Real.log (t0 : ℝ) :=
                  div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.log_pos (by linarith)) hL0_le
          linarith
        have hL1S_pos : 0 < (L1 : ℝ) / (LOG_SCALE : ℝ) := div_pos hL1_pos hS_pos
        have hinv1 : 1 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ≤ 1 / Real.log x :=
          one_div_le_one_div_of_le hx_log_pos hL1_le
        have hinv2 : 1 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 ≤ 1 / Real.log x ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hx_log_pos 2) (pow_le_pow_left₀ hx_log_pos.le hL1_le 2)
        have hbrack_ge : 1.95 + 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) +
            19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ) ≤
            1.95 + 3.9 / Real.log x + 19.5 / Real.log x ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ) := by
          have h1 : 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ≤ 3.9 / Real.log x := by
            simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv1 (by norm_num : (0 : ℝ) ≤ 3.9)
          have h2 : 19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 ≤ 19.5 / Real.log x ^ 2 := by
            simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv2 (by norm_num : (0 : ℝ) ≤ 19.5)
          linarith
        have hbrack_pos : 0 ≤ 1.95 + 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) +
            19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ) := by
          have hlt_r : (C_hi : ℝ) * (L1 : ℝ) * (L1 : ℝ) <
              195000 * (L1 : ℝ) * (L1 : ℝ) + 390000 * (LOG_SCALE : ℝ) * (L1 : ℝ) +
              1950000 * (LOG_SCALE : ℝ) * (LOG_SCALE : ℝ) := by
            exact_mod_cast hbrack_strict
          have hden_pos : 0 < (C_SCALE : ℝ) * (L1 : ℝ) ^ 2 := mul_pos hC_pos (pow_pos hL1_pos 2)
          have heq : 1.95 + 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) +
              19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ) =
              (195000 * (L1 : ℝ) * (L1 : ℝ) + 390000 * (LOG_SCALE : ℝ) * (L1 : ℝ) +
               1950000 * (LOG_SCALE : ℝ) * (LOG_SCALE : ℝ) - (C_hi : ℝ) * (L1 : ℝ) * (L1 : ℝ)) /
              ((C_SCALE : ℝ) * (L1 : ℝ) ^ 2) := by
            have hCS : (C_SCALE : ℝ) = 100000 := by norm_num [C_SCALE]
            rw [hCS]
            field_simp [hS_pos.ne', hL1_pos.ne']
            ring
          rw [heq]
          exact div_nonneg (by linarith) hden_pos.le
        have hmain_r : (acc' : ℝ) * (SQRT_SCALE : ℝ) * (L0 : ℝ) * (L1 : ℝ) * (L1 : ℝ) ≤
            (s0Lo : ℝ) * (LOG_SCALE : ℝ) *
            (195000 * (L1 : ℝ) * (L1 : ℝ) + 390000 * (LOG_SCALE : ℝ) * (L1 : ℝ) +
             1950000 * (LOG_SCALE : ℝ) * (LOG_SCALE : ℝ) - (C_hi : ℝ) * (L1 : ℝ) * (L1 : ℝ)) := by
          have hsub_cast : (((195000 * L1 * L1 + 390000 * LOG_SCALE * L1 +
              1950000 * LOG_SCALE * LOG_SCALE - C_hi * L1 * L1 : ℕ) : ℝ)) =
              195000 * (L1 : ℝ) * (L1 : ℝ) + 390000 * (LOG_SCALE : ℝ) * (L1 : ℝ) +
              1950000 * (LOG_SCALE : ℝ) * (LOG_SCALE : ℝ) - (C_hi : ℝ) * (L1 : ℝ) * (L1 : ℝ) := by
            have h1 := Nat.cast_sub (R := ℝ) hbrack_strict.le
            push_cast at h1; exact h1
          have hm : (acc' : ℝ) * (SQRT_SCALE : ℝ) * (L0 : ℝ) * (L1 : ℝ) * (L1 : ℝ) ≤
              (s0Lo : ℝ) * (LOG_SCALE : ℝ) *
              (((195000 * L1 * L1 + 390000 * LOG_SCALE * L1 +
                1950000 * LOG_SCALE * LOG_SCALE - C_hi * L1 * L1 : ℕ) : ℝ)) := by
            exact_mod_cast hmain_nat
          rwa [hsub_cast] at hm
        have hacc_le_prod : (acc' : ℝ) / (C_SCALE : ℝ) ≤
            (((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) / ((L0 : ℝ) / (LOG_SCALE : ℝ))) *
            (1.95 + 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) +
             19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ)) := by
          have hden_pos : 0 < (C_SCALE : ℝ) * (SQRT_SCALE : ℝ) * (L0 : ℝ) * (L1 : ℝ) ^ 2 :=
            mul_pos (mul_pos (mul_pos hC_pos hSQ_pos) hL0_pos) (pow_pos hL1_pos 2)
          rw [← sub_nonneg]
          have heq : (((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) / ((L0 : ℝ) / (LOG_SCALE : ℝ))) *
              (1.95 + 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) +
               19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ)) -
              (acc' : ℝ) / (C_SCALE : ℝ) =
              ((s0Lo : ℝ) * (LOG_SCALE : ℝ) *
               (195000 * (L1 : ℝ) * (L1 : ℝ) + 390000 * (LOG_SCALE : ℝ) * (L1 : ℝ) +
                1950000 * (LOG_SCALE : ℝ) * (LOG_SCALE : ℝ) - (C_hi : ℝ) * (L1 : ℝ) * (L1 : ℝ)) -
               (acc' : ℝ) * (SQRT_SCALE : ℝ) * (L0 : ℝ) * (L1 : ℝ) * (L1 : ℝ)) /
              ((C_SCALE : ℝ) * (SQRT_SCALE : ℝ) * (L0 : ℝ) * (L1 : ℝ) ^ 2) := by
            have hCS : (C_SCALE : ℝ) = 100000 := by norm_num [C_SCALE]
            rw [hCS]
            field_simp [hS_pos.ne', hSQ_pos.ne', hL0_pos.ne', hL1_pos.ne']
            ring
          rw [heq]
          exact div_nonneg (by linarith) hden_pos.le
        have hprod_le : (((s0Lo : ℝ) / (SQRT_SCALE : ℝ)) / ((L0 : ℝ) / (LOG_SCALE : ℝ))) *
            (1.95 + 3.9 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) +
             19.5 / ((L1 : ℝ) / (LOG_SCALE : ℝ)) ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ)) ≤
            (Real.sqrt x / Real.log x) *
            (1.95 + 3.9 / Real.log x + 19.5 / Real.log x ^ 2 - (C_hi : ℝ) / (C_SCALE : ℝ)) :=
          mul_le_mul hfac_ge hbrack_ge hbrack_pos (div_nonneg (Real.sqrt_nonneg x) hx_log_pos.le)
        have hrhs_eq : targetRHS x =
            (Real.sqrt x / Real.log x) * (1.95 + 3.9 / Real.log x + 19.5 / Real.log x ^ 2) := by
          unfold targetRHS IEANTN.margin; simp
        rw [hrhs_eq]
        linarith
      -- Step 4: Update acc invariant at t1 and recurse.
      have hacc1 : (IEANTN.li 100000 - IEANTN.primeCounting 100000 -
              (100000 - Chebyshev.theta 100000) / Real.log 100000) +
            ∫ t in (100000 : ℝ)..(t1 : ℝ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2) ≤
            (acc' : ℝ) / (C_SCALE : ℝ) := by
        have hint_split : ∫ t in (100000 : ℝ)..(t1 : ℝ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2) =
            (∫ t in (100000 : ℝ)..(t0 : ℝ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2)) +
            ∫ t in (t0 : ℝ)..(t1 : ℝ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_subThetaKernel (by norm_num) (by exact_mod_cast (by omega : 2 ≤ t0)))
            (intervalIntegrable_subThetaKernel (by exact_mod_cast (by omega : 2 ≤ t0))
              (by exact_mod_cast (by omega : 2 ≤ t1)))).symm
        have hcast : (acc' : ℝ) / (C_SCALE : ℝ) = (acc : ℝ) / (C_SCALE : ℝ) + (stepI : ℝ) / (C_SCALE : ℝ) := by
          dsimp [acc']; push_cast; ring
        linarith [hstep_int (t1 : ℝ) (by exact_mod_cast ht01.le) le_rfl]
      have hrec := ih hres (by omega) ht1_hi hacc1 hth2' hr2_le hth3' hr3_le
      refine ⟨le_trans ht01.le hrec.1, fun _ x hxt0 hxe ↦ ?_⟩
      by_cases hxt1 : x ≤ (t1 : ℝ)
      · exact hcov x hxt0 hxt1
      · push Not at hxt1
        have hlt_end : t1 < tEnd := by
          by_contra hge
          have heq : tEnd = t1 := by omega
          rw [heq] at hxe
          linarith
        exact hrec.2 hlt_end x hxt1.le hxe

/-- 200 log-spaced integer knots covering `[100000, 10^7]`. -/
def largeKnots : List ℕ :=
  [102329, 104713, 107152, 109648, 112202, 114815, 117490, 120226, 123027, 125893, 128825,
   131826, 134896, 138038, 141254, 144544, 147911, 151356, 154882, 158489, 162181, 165959,
   169824, 173780, 177828, 181970, 186209, 190546, 194984, 199526, 204174, 208930, 213796,
   218776, 223872, 229087, 234423, 239883, 245471, 251189, 257040, 263027, 269153, 275423,
   281838, 288403, 295121, 301995, 309030, 316228, 323594, 331131, 338844, 346737, 354813,
   363078, 371535, 380189, 389045, 398107, 407380, 416869, 426580, 436516, 446684, 457088,
   467735, 478630, 489779, 501187, 512861, 524807, 537032, 549541, 562341, 575440, 588844,
   602560, 616595, 630957, 645654, 660693, 676083, 691831, 707946, 724436, 741310, 758578,
   776247, 794328, 812831, 831764, 851138, 870964, 891251, 912011, 933254, 954993, 977237,
   1000000, 1023293, 1047129, 1071519, 1096478, 1122018, 1148154, 1174898, 1202264, 1230269,
   1258925, 1288250, 1318257, 1348963, 1380384, 1412538, 1445440, 1479108, 1513561, 1548817,
   1584893, 1621810, 1659587, 1698244, 1737801, 1778279, 1819701, 1862087, 1905461, 1949845,
   1995262, 2041738, 2089296, 2137962, 2187762, 2238721, 2290868, 2344229, 2398833, 2454709,
   2511886, 2570396, 2630268, 2691535, 2754229, 2818383, 2884032, 2951209, 3019952, 3090295,
   3162278, 3235937, 3311311, 3388442, 3467369, 3548134, 3630781, 3715352, 3801894, 3890451,
   3981072, 4073803, 4168694, 4265795, 4365158, 4466836, 4570882, 4677351, 4786301, 4897788,
   5011872, 5128614, 5248075, 5370318, 5495409, 5623413, 5754399, 5888437, 6025596, 6165950,
   6309573, 6456542, 6606934, 6760830, 6918310, 7079458, 7244360, 7413102, 7585776, 7762471,
   7943282, 8128305, 8317638, 8511380, 8709636, 8912509, 9120108, 9332543, 9549926, 9772372,
   10000000]

private theorem largeKnots_check :
    checkLargeSteps 100000 1090000 0 0 0 0 largeKnots = some (10000000, 6312656) := by
  decide +kernel

theorem large_range_bound (h62 : ButheNumerics.v1.eq_6_2)
    {x : ℝ} (hx100 : 100000 ≤ x) (hx7 : x ≤ 10 ^ (7 : ℕ)) :
    IEANTN.li x - IEANTN.primeCounting x ≤ targetRHS x := by
  have hacc0 : (IEANTN.li 100000 - IEANTN.primeCounting 100000 -
        (100000 - Chebyshev.theta 100000) / Real.log 100000) +
      ∫ t in (100000 : ℝ)..(100000 : ℕ), (t - Chebyshev.theta t) / (t * Real.log t ^ 2) ≤
      (1090000 : ℝ) / (C_SCALE : ℝ) := by
    have h0 : ∫ t in (100000 : ℝ)..((100000 : ℕ) : ℝ),
        (t - Chebyshev.theta t) / (t * Real.log t ^ 2) = 0 := by
      norm_num
    rw [h0, add_zero]
    have hA := neg_A_100000_le
    norm_num [C_SCALE] at *
    linarith
  have hth0 : Chebyshev.theta ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) / (LOG_SCALE : ℝ) := by
    simp [Chebyshev.theta]
  have hres := checkLargeSteps_sound h62 largeKnots_check (by norm_num) (by norm_num)
    hacc0 hth0 (by norm_num) hth0 (by norm_num)
  have hx7' : x ≤ ((10000000 : ℕ) : ℝ) := by norm_num at hx7 ⊢; linarith
  exact hres.2 (by norm_num) x (by norm_num; linarith) hx7'

end ButheNumericsPiSol
