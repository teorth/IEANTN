/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Primorial
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions
import IEANTN.Nodes.MT.v3.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Proof of `MT.v3.corollary_1`

Proves Mossinghoff–Trudgian §7 Corollary 1 (`HasClassicalBound Eθ √(8/(17π)) (1/4) 1 (1263/200) 149`)
across `[149, 599]` (kernel primorial check), `(599, e⁴⁰]` (`Buthe2016.v1` + `PlattTrudgian.v1`),
`[e⁴⁰, e⁷²⁹]` (`BKLNW.v2`), and `[e⁷²⁹, ∞)` (`FKS2.v1.corollary_14`).
-/

namespace MT.v3.Dev

open IEANTN Real

private noncomputable def Rmt : ℝ := 1263 / 200
private noncomputable def Amt : ℝ := Real.sqrt (8 / (17 * Real.pi))
private noncomputable def mtBound (x : ℝ) : ℝ := admissibleBound Amt (1 / 4) 1 Rmt x

/-! ### Part 1: Monotonicity and lower bounds of `mtBound` -/

private theorem Amt_ge : (387 / 1000 : ℝ) ≤ Amt := by
  unfold Amt
  rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d4]

private theorem mtBound_eq (x : ℝ) (hx : 1 ≤ x) :
    mtBound x = Amt * Real.sqrt (Real.sqrt (Real.log x / Rmt)) *
      Real.exp (-Real.sqrt (Real.log x / Rmt)) := by
  unfold mtBound admissibleBound
  have hu : 0 ≤ Real.log x / Rmt := div_nonneg (Real.log_nonneg hx) (by unfold Rmt; norm_num)
  have h1 : (Real.log x / Rmt) ^ ((1 : ℝ) / 2) = Real.sqrt (Real.log x / Rmt) :=
    (Real.sqrt_eq_rpow _).symm
  have h2 : (Real.log x / Rmt) ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt (Real.log x / Rmt)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu]; norm_num
  rw [h1, h2]; ring_nf

private theorem pow_mul_exp_neg_antitone {k : ℕ} {c a : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hka : (k : ℝ) ≤ c * a) :
    AntitoneOn (fun t : ℝ ↦ t ^ k * Real.exp (-c * t)) (Set.Ici a) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ k * Real.exp (-c * s))
      ((k : ℝ) * t ^ (k - 1) * Real.exp (-c * t) + t ^ k * (Real.exp (-c * t) * (-c))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
      simpa using hasDerivAt_pow k t
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-c)
    exact h1.mul ((Real.hasDerivAt_exp (-c * t)).comp t hlin)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hd t).deriv]
  have hta : a < t := Set.mem_Ioi.mp ht
  have ht0 : 0 < t := lt_of_le_of_lt ha hta
  rcases k with _ | k
  · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  · rw [Nat.add_sub_cancel, show ((k + 1 : ℕ) : ℝ) * t ^ k * Real.exp (-c * t) +
        t ^ (k + 1) * (Real.exp (-c * t) * (-c)) =
        t ^ k * (((k + 1 : ℕ) : ℝ) - c * t) * Real.exp (-c * t) by rw [pow_succ]; ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)) (Real.exp_pos _).le

private theorem phi_antitone :
    AntitoneOn (fun s : ℝ ↦ Real.sqrt s * Real.exp (-s)) (Set.Ici (1 / 2 : ℝ)) := by
  have hd (s : ℝ) (hs : s ≠ 0) : HasDerivAt (fun t : ℝ ↦ Real.sqrt t * Real.exp (-t))
      ((1 / (2 * Real.sqrt s)) * Real.exp (-s) + Real.sqrt s * (Real.exp (-s) * (-1))) s :=
    (Real.hasDerivAt_sqrt hs).mul ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (Real.continuous_sqrt.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    (fun s hs ↦ (hd s (by rw [interior_Ici] at hs; linarith [Set.mem_Ioi.mp hs])).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ici] at hs
  have hspos : (0 : ℝ) < s := by linarith [Set.mem_Ioi.mp hs]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
  rw [(hd s hspos.ne').deriv, show (1 / (2 * Real.sqrt s)) * Real.exp (-s) +
      Real.sqrt s * (Real.exp (-s) * (-1)) = (1 - 2 * s) / (2 * Real.sqrt s) * Real.exp (-s) by
      field_simp [hsq.ne']; rw [Real.sq_sqrt hspos.le]; ring]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hs]) (by positivity)) (Real.exp_pos _).le

private theorem mtBound_anti {x y : ℝ} (hx : 149 ≤ x) (hxy : x ≤ y) : mtBound y ≤ mtBound x := by
  rw [mtBound_eq x (by linarith), mtBound_eq y (by linarith)]
  have hlog149 : (2 : ℝ) < Real.log 149 := by
    rw [lt_log_iff_exp_lt (by norm_num),
      show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlx : (2 : ℝ) < Real.log x := lt_of_lt_of_le hlog149 (Real.log_le_log (by norm_num) hx)
  have hsu : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log x / Rmt) := by
    rw [Real.le_sqrt (by norm_num) (by unfold Rmt; linarith)]; unfold Rmt; linarith
  have hsle : Real.sqrt (Real.log x / Rmt) ≤ Real.sqrt (Real.log y / Rmt) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hxy) (by unfold Rmt; norm_num))
  have hphi := phi_antitone hsu (le_trans hsu hsle) hsle
  dsimp only at hphi
  nlinarith [show 0 ≤ Amt from Real.sqrt_nonneg _]

private theorem mtBound_ge_of_bounds {x s_lo s_hi r_lo : ℝ} {n : ℕ}
    (hx : 1 ≤ x) (hslo0 : 0 ≤ s_lo) (hshi0 : 0 ≤ s_hi) (hrlo0 : 0 ≤ r_lo)
    (hn : 0 < n) (hshile : s_hi ≤ n)
    (h1 : s_lo ^ 2 ≤ Real.log x / Rmt) (h2 : Real.log x / Rmt ≤ s_hi ^ 2) (h3 : r_lo ^ 2 ≤ s_lo) :
    (387 / 1000 : ℝ) * r_lo * (1 - s_hi / (n : ℝ)) ^ n ≤ mtBound x := by
  rw [mtBound_eq x hx]
  set s := Real.sqrt (Real.log x / Rmt)
  have hs_ge : s_lo ≤ s := (Real.le_sqrt hslo0 (by nlinarith)).mpr h1
  have hs_le : s ≤ s_hi := (Real.sqrt_le_left hshi0).mpr h2
  have hsqrt_ge : r_lo ≤ Real.sqrt s := (Real.le_sqrt hrlo0 (by linarith)).mpr (by linarith)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbase : 0 ≤ 1 - s_hi / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn').mpr hshile)
  have hexp : (1 - s_hi / (n : ℝ)) ^ n ≤ Real.exp (-s) := by
    calc (1 - s_hi / (n : ℝ)) ^ n
        ≤ (Real.exp (-(s_hi / (n : ℝ)))) ^ n :=
          pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp (-(s_hi / (n : ℝ)))]) n
      _ = Real.exp (-s_hi) := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hn'.ne']
      _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul (mul_le_mul Amt_ge hsqrt_ge hrlo0 (Real.sqrt_nonneg _)) hexp
    (pow_nonneg hbase n) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem log_599_bounds : (638 / 100 : ℝ) ≤ Real.log 599 ∧ Real.log 599 ≤ 64083 / 10000 := by
  have hsplit : Real.log 599 = 9 * Real.log 2 + Real.log (599 / 512) := by
    rw [show (599 : ℝ) = (2 : ℝ) ^ (9 : ℕ) * (599 / 512) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hlo : 87 / 599 ≤ Real.log (599 / 512) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 512 / 599 by norm_num)
    have h2 : Real.log (512 / 599) = -Real.log (599 / 512) := by rw [← Real.log_inv]; norm_num
    linarith
  have hhi : Real.log (599 / 512) ≤ 87 / 512 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 599 / 512 by norm_num)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem mtBound_599_ge : (136 / 1000 : ℝ) ≤ mtBound 599 :=
  le_trans (by norm_num) (mtBound_ge_of_bounds (x := 599) (s_lo := 1) (s_hi := 1008 / 1000)
    (r_lo := 1) (n := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold Rmt; linarith [log_599_bounds.1])
    (by unfold Rmt; linarith [log_599_bounds.2]) (by norm_num))

private theorem mtBound_exp10_ge : (1 / 10 : ℝ) ≤ mtBound (Real.exp 10) :=
  le_trans (by norm_num) (mtBound_ge_of_bounds (x := Real.exp 10) (s_lo := 1258 / 1000)
    (s_hi := 1259 / 1000) (r_lo := 1121 / 1000) (n := 8) (Real.one_le_exp (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.log_exp]; unfold Rmt; norm_num) (by rw [Real.log_exp]; unfold Rmt; norm_num) (by norm_num))

private theorem mtBound_exp40_ge : (35 / 1000 : ℝ) ≤ mtBound (Real.exp 40) :=
  le_trans (by norm_num) (mtBound_ge_of_bounds (x := Real.exp 40) (s_lo := 2516 / 1000)
    (s_hi := 2517 / 1000) (r_lo := 1586 / 1000) (n := 16) (Real.one_le_exp (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.log_exp]; unfold Rmt; norm_num) (by rw [Real.log_exp]; unfold Rmt; norm_num) (by norm_num))

private theorem mtBound_exp729_ge : (2 / 100000 : ℝ) ≤ mtBound (Real.exp 729) := by
  rw [mtBound_eq (Real.exp 729) (Real.one_le_exp (by norm_num)), Real.log_exp]
  set s := Real.sqrt (729 / Rmt)
  have hs_ge : (1074 / 100 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by unfold Rmt; norm_num)]; unfold Rmt; norm_num
  have hs_le : s ≤ 11 := by rw [Real.sqrt_le_left (by norm_num)]; unfold Rmt; norm_num
  have hsqrt_ge : (327 / 100 : ℝ) ≤ Real.sqrt s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have he11 : Real.exp 11 ≤ (272 / 100 : ℝ) ^ 11 := by
    rw [show Real.exp 11 = (Real.exp 1) ^ 11 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 11
  have hexp : ((272 / 100 : ℝ) ^ 11)⁻¹ ≤ Real.exp (-s) :=
    le_trans (inv_anti₀ (Real.exp_pos 11) he11) (by rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith))
  exact le_trans (by norm_num) (mul_le_mul (mul_le_mul Amt_ge hsqrt_ge (by norm_num) (Real.sqrt_nonneg _))
    hexp (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-! ### Part 2: Regime 1 (`149 ≤ x ≤ 599`), kernel-checked primorial bit-lengths -/

private def noDivisorFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => n < d * d || (n % d != 0 && noDivisorFrom n k (d + 1))

private theorem noDivisorFrom_iff (n k d : ℕ) :
    noDivisorFrom n k d = true ↔ ∀ m, d ≤ m → m < d + k → m * m ≤ n → ¬m ∣ n := by
  induction k generalizing d with
  | zero => simp only [noDivisorFrom, true_iff]; intro m h1 h2; omega
  | succ k ih =>
    simp only [noDivisorFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro (h | ⟨hd, h⟩) m hm1 hm2 hm3
      · exact absurd (Nat.mul_le_mul hm1 hm1) (by omega)
      · rcases hm1.eq_or_lt with rfl | hm1
        · exact fun hdvd ↦ hd (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h m hm1 (by omega) hm3
    · intro h
      by_cases hn : n < d * d
      · exact Or.inl hn
      · exact Or.inr ⟨fun h0 ↦ h d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0),
          fun m hm1 hm2 ↦ h m (by omega) (by omega)⟩

private def isPrime (n : ℕ) : Bool := 2 ≤ n && noDivisorFrom n n 2

private theorem isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Bool.and_eq_true, decide_eq_true_eq, noDivisorFrom_iff, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ⟨fun h hm hsq ↦
    h hm (by nlinarith [Nat.le_sqrt.mp hsq]) (Nat.le_sqrt.mp hsq), fun h hm _ hsq ↦ h hm (Nat.le_sqrt.mpr hsq)⟩

private theorem primorial_succ_eq (n : ℕ) :
    primorial (n + 1) = if isPrime (n + 1) then primorial n * (n + 1) else primorial n := by
  unfold primorial; rw [Finset.range_add_one, Finset.filter_insert]
  have hmem : n + 1 ∉ (Finset.range (n + 1)).filter Nat.Prime := by simp
  split_ifs with h1 h2 h2
  · rw [Finset.prod_insert hmem, mul_comm]
  · exact absurd ((isPrime_iff _).mpr h1) h2
  · exact absurd ((isPrime_iff _).mp h2) h1
  · rfl

private def bumpPow2 : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, k, p => (k, p)
  | fuel + 1, acc, k, p => if 2 * p ≤ acc then bumpPow2 fuel acc (k + 1) (2 * p) else (k, p)

private theorem bumpPow2_pow (fuel acc k p : ℕ) (hp : p = 2 ^ k) :
    (bumpPow2 fuel acc k p).2 = 2 ^ (bumpPow2 fuel acc k p).1 := by
  induction fuel generalizing k p with
  | zero => exact hp
  | succ fuel ih =>
    simp only [bumpPow2]; split_ifs
    · exact ih (k + 1) (2 * p) (by rw [hp, pow_succ'])
    · exact hp

private def checkRange : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | steps + 1, n, acc, k, p =>
    let n' := n + 1
    let acc' := if isPrime n' then acc * n' else acc
    let kp' := if isPrime n' then bumpPow2 11 acc' k p else (k, p)
    let ok := kp'.2 ≤ acc' && acc' < 2 * kp'.2 &&
      (if n' < 149 then true
       else (kp'.1 + 1) * 69314719 ≤ 113500000 * n' && 86500000 * (n' + 1) ≤ kp'.1 * 69314718)
    ok && checkRange steps n' acc' kp'.1 kp'.2

private theorem checkRange_599 : checkRange 599 0 1 0 1 = true := by decide +kernel

private theorem checkRange_sound :
    ∀ steps n acc k p, acc = primorial n → p = 2 ^ k → checkRange steps n acc k p = true →
      ∀ m, n < m → m ≤ n + steps → 149 ≤ m →
        ∃ j : ℕ, 2 ^ j ≤ primorial m ∧ primorial m < 2 ^ (j + 1) ∧
          (j + 1) * 69314719 ≤ 113500000 * m ∧ 86500000 * (m + 1) ≤ j * 69314718
  | 0, _, _, _, _, _, _, _, _, hm1, hm2, _ => by omega
  | steps + 1, n, acc, k, p, hacc, hp, hchk, m, hm1, hm2, hm149 => by
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hle, hlt⟩, hcond⟩, hrest⟩
    set kp' := if isPrime (n + 1) then
      bumpPow2 11 (if isPrime (n + 1) then acc * (n + 1) else acc) k p else (k, p)
    have hacc' : (if isPrime (n + 1) then acc * (n + 1) else acc) = primorial (n + 1) := by
      rw [hacc, ← primorial_succ_eq]
    have hp' : kp'.2 = 2 ^ kp'.1 := by
      dsimp only [kp']; split_ifs
      · exact bumpPow2_pow _ _ _ _ hp
      · exact hp
    by_cases heq : m = n + 1
    · subst heq; split_ifs at hcond with hlt149
      · omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨kp'.1, by rwa [← hp', ← hacc'], by rw [pow_succ', ← hp', ← hacc']; exact hlt, hcond.1, hcond.2⟩
    · exact checkRange_sound steps (n + 1) _ kp'.1 kp'.2 hacc' hp' hrest m (by omega) (by omega) hm149

private theorem regime1 {x : ℝ} (hx1 : 149 ≤ x) (hx2 : x ≤ 599) : Eθ x ≤ mtBound x := by
  set n := ⌊x⌋₊
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn1 : 149 ≤ n := Nat.le_floor (by exact_mod_cast hx1)
  have hn2 : n ≤ 599 := by exact_mod_cast (show (n : ℝ) ≤ (599 : ℕ) by push_cast; linarith)
  obtain ⟨j, hj1, hj2, hup, hlo⟩ :=
    checkRange_sound 599 0 1 0 1 primorial_zero.symm rfl checkRange_599 n (by omega) (by omega) hn1
  have hθ : Chebyshev.theta x = Real.log (primorial n) := Chebyshev.theta_eq_log_primorial x
  have hθ_lo : (j : ℝ) * Real.log 2 ≤ Chebyshev.theta x := by
    rw [hθ]; calc (j : ℝ) * Real.log 2 = Real.log ((2 ^ j : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]
      _ ≤ Real.log (primorial n) := Real.log_le_log (by positivity) (by exact_mod_cast hj1)
  have hθ_hi : Chebyshev.theta x ≤ ((j : ℝ) + 1) * Real.log 2 := by
    rw [hθ]; calc Real.log (primorial n)
        ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast primorial_pos n) (by exact_mod_cast hj2.le)
      _ = ((j : ℝ) + 1) * Real.log 2 := by push_cast; rw [Real.log_pow]; push_cast; ring
  have hupR : ((j : ℝ) + 1) * 69314719 ≤ 113500000 * (n : ℝ) := by exact_mod_cast hup
  have hloR : 86500000 * ((n : ℝ) + 1) ≤ (j : ℝ) * 69314718 := by exact_mod_cast hlo
  have hEθ : Eθ x ≤ 135 / 1000 := by
    unfold Eθ; rw [div_le_iff₀ (by linarith), abs_le]
    constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  exact le_trans hEθ (le_trans (by norm_num) (le_trans mtBound_599_ge (mtBound_anti hx1 hx2)))

/-! ### Part 3: Regime 2 (`599 < x ≤ exp 40`), Büthe (2016) + Platt–Trudgian -/

private theorem regime2
    (hbuthe : Buthe2016.v1.theorem_2_theta) (hrh : PlattTrudgian.v1.rh_up_to)
    {x : ℝ} (hx1 : 599 < x) (hx2 : x ≤ Real.exp 40) : Eθ x ≤ mtBound x := by
  have hxpos : 0 < x := by linarith
  have hlogx_gt : (638 / 100 : ℝ) < Real.log x :=
    lt_of_le_of_lt log_599_bounds.1 (Real.log_lt_log (by norm_num) hx1)
  have hwr : Buthe2016.v1.withinRange (3 * 10 ^ (12 : ℕ)) x := by
    unfold Buthe2016.v1.withinRange
    have hdiv : x / Real.log x ≤ Real.exp 40 :=
      le_trans (by simpa using div_le_div_of_nonneg_left hxpos.le zero_lt_one (by linarith)) hx2
    have hsq : Real.sqrt (x / Real.log x) ≤ Real.exp 20 := by
      calc Real.sqrt (x / Real.log x) ≤ Real.sqrt (Real.exp 40) := Real.sqrt_le_sqrt hdiv
        _ = Real.exp 20 := by
            rw [show (40 : ℝ) = 20 + 20 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 20).le]
    have he20 : Real.exp 20 ≤ (272 / 100 : ℝ) ^ 20 := by
      rw [show Real.exp 20 = (Real.exp 1) ^ 20 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 20
    have : 4.92 * Real.sqrt (x / Real.log x) ≤ 4.92 * (272 / 100 : ℝ) ^ 20 := by nlinarith
    linarith [show (4.92 : ℝ) * (272 / 100 : ℝ) ^ 20 ≤ 3 * 10 ^ (12 : ℕ) by norm_num]
  have hdivx : Real.sqrt x / x = Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]; ring_nf
    calc Real.sqrt x / x = Real.exp (Real.log x / 2) / Real.exp (Real.log x) := by rw [hsq, Real.exp_log hxpos]
      _ = Real.exp (-(1 / 2 : ℝ) * Real.log x) := by rw [← Real.exp_sub]; congr 1; ring
  have hθ : Eθ x ≤ (Real.log x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) / (8 * Real.pi) := by
    unfold Eθ
    have hrew : Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi) / x =
        (Real.log x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) / (8 * Real.pi) := by
      rw [← hdivx]; ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right (hbuthe (3 * 10 ^ (12 : ℕ)) hrh x hx1 hwr) hxpos.le
  have hpi : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hanti := pow_mul_exp_neg_antitone (k := 2) (c := 1 / 2) (a := 4)
    (by norm_num) (by norm_num) (by norm_num)
  by_cases h10 : x ≤ Real.exp 10
  · have hmono := hanti (show (4 : ℝ) ≤ Real.log 599 by linarith [log_599_bounds.1])
      (show (4 : ℝ) ≤ Real.log x by linarith) (Real.log_le_log (by norm_num) hx1.le)
    dsimp only at hmono
    have h599eq : (Real.log 599) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log 599) =
        (Real.log 599) ^ 2 / Real.sqrt 599 := by
      rw [show Real.sqrt 599 = Real.exp (Real.log 599 / 2) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf,
        show -(1 / 2 : ℝ) * Real.log 599 = -(Real.log 599 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    have hsq599 : (244 / 10 : ℝ) ≤ Real.sqrt 599 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hnum : (Real.log 599) ^ 2 ≤ (641 / 100 : ℝ) ^ 2 := by nlinarith [log_599_bounds.1, log_599_bounds.2]
    have hval : (Real.log x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) / (8 * Real.pi) ≤ 1 / 10 := by
      calc (Real.log x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) / (8 * Real.pi)
          ≤ (Real.log 599) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log 599) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hmono (by positivity)
        _ = (Real.log 599) ^ 2 / (8 * Real.pi * Real.sqrt 599) := by rw [h599eq]; ring
        _ ≤ (641 / 100 : ℝ) ^ 2 / (8 * (31415 / 10000) * (244 / 10)) := by gcongr
        _ ≤ 1 / 10 := by norm_num
    exact le_trans hθ (le_trans hval (le_trans mtBound_exp10_ge (mtBound_anti (by linarith) h10)))
  · push Not at h10
    have hlog10 : (10 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) h10.le
    have hmono := hanti (show (4 : ℝ) ≤ 10 by norm_num) (show (4 : ℝ) ≤ Real.log x by linarith) hlog10
    dsimp only at hmono
    have he5 : (271 / 100 : ℝ) ^ 5 ≤ Real.exp 5 := by
      rw [show Real.exp 5 = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    have hval : (Real.log x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) / (8 * Real.pi) ≤ 35 / 1000 := by
      calc (Real.log x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log x) / (8 * Real.pi)
          ≤ (10 : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * 10) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hmono (by positivity)
        _ = 100 / (8 * Real.pi * Real.exp 5) := by
            rw [show -(1 / 2 : ℝ) * 10 = -5 by norm_num, Real.exp_neg]; ring
        _ ≤ 100 / (8 * (31415 / 10000) * (271 / 100 : ℝ) ^ 5) := by gcongr
        _ ≤ 35 / 1000 := by norm_num
    exact le_trans hθ (le_trans hval (le_trans mtBound_exp40_ge (mtBound_anti (by linarith) hx2)))

/-! ### Part 4: Regime 3 (`exp 40 ≤ x ≤ exp 729`), `BKLNW.v2` -/

private theorem bklnw_f_le {y : ℝ} (hy : 1 ≤ y) : BKLNW.v2.f y ≤ Real.log y / Real.log 2 := by
  unfold BKLNW.v2.f
  have hsum : ∑ k ∈ Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊, y ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤
      ∑ _k ∈ Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊, (1 : ℝ) := by
    refine Finset.sum_le_sum fun k hk ↦ Real.rpow_le_one_of_one_le_of_nonpos hy ?_
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [sub_nonpos, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  calc ∑ k ∈ Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊, y ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
      ≤ ((Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊).card : ℝ) := by simpa using hsum
    _ ≤ (⌊Real.log y / Real.log 2⌋₊ : ℝ) := by
        exact_mod_cast (show (Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊).card ≤
          ⌊Real.log y / Real.log 2⌋₊ by rw [Nat.card_Icc]; omega)
    _ ≤ Real.log y / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hy) (Real.log_pos (by norm_num)).le)

private theorem bklnw_a2_40_le : BKLNW.v2.a₂ 40 ≤ 120 := by
  unfold BKLNW.v2.a₂
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hf1 : BKLNW.v2.f (Real.exp 40) ≤ 60 := by
    calc BKLNW.v2.f (Real.exp 40) ≤ 40 / Real.log 2 := by
          simpa [Real.log_exp] using bklnw_f_le (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 40))
      _ ≤ 40 / (69 / 100) := by gcongr
      _ ≤ 60 := by norm_num
  have hf2 : BKLNW.v2.f ((2 : ℝ) ^ (⌊(40 : ℝ) / Real.log 2⌋₊ + 1)) ≤ 60 := by
    set m := ⌊(40 : ℝ) / Real.log 2⌋₊
    have hm : (m : ℝ) ≤ 40 / Real.log 2 := Nat.floor_le (div_nonneg (by norm_num) (by linarith))
    have hdiv : 40 / Real.log 2 ≤ 40 / (69 / 100) := by gcongr
    calc BKLNW.v2.f ((2 : ℝ) ^ (m + 1))
        ≤ Real.log ((2 : ℝ) ^ (m + 1)) / Real.log 2 := bklnw_f_le (one_le_pow₀ (by norm_num))
      _ = (m : ℝ) + 1 := by rw [Real.log_pow, mul_div_cancel_right₀ _ (by linarith)]; push_cast; ring
      _ ≤ 40 / (69 / 100) + 1 := by linarith
      _ ≤ 60 := by norm_num
  nlinarith [max_le hf1 hf2]

private theorem rpow_div_self_le {x p : ℝ} {n : ℕ}
    (hx : Real.exp 40 ≤ x) (hp : p - 1 ≤ 0) (hn : (n : ℝ) ≤ 40 * (1 - p)) :
    x ^ p / x ≤ (2 : ℝ)⁻¹ ^ n := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 40) hx
  have h1 : x ^ p / x = x ^ (p - 1) := by
    conv_lhs => arg 2; rw [← Real.rpow_one x]
    exact (Real.rpow_sub hxpos p 1).symm
  rw [h1]
  calc x ^ (p - 1) ≤ (Real.exp 40) ^ (p - 1) := Real.rpow_le_rpow_of_nonpos (Real.exp_pos 40) hx hp
    _ = Real.exp (40 * (p - 1)) := (Real.exp_mul 40 (p - 1)).symm
    _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1)⁻¹ ^ n := by rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, mul_one]
    _ ≤ (2 : ℝ)⁻¹ ^ n :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])) n

private theorem regime3
    (htab : BKLNW.v2.table8_psi_bound_above) (hcor51 : BKLNW.v2.corollary_5_1)
    {x : ℝ} (hx1 : Real.exp 40 ≤ x) (hx2 : x ≤ Real.exp 729) : Eθ x ≤ mtBound x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 40) hx1
  have hpsi : |Chebyshev.psi x - x| ≤ 1.93378e-8 * x :=
    htab ((40 : ℕ), (1.93378e-8 : ℝ)) (by simp [BKLNW.v1.table8]) x
      (by simpa using hx1) (le_trans hx2 (Real.exp_le_exp.mpr (by norm_num)))
  have hlog10 : (40 : ℝ) ≤ 38 * Real.log 10 := by
    have h8 : 3 * Real.log 2 ≤ Real.log 10 := by
      calc 3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log 10 := Real.log_le_log (by positivity) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have hdiff := hcor51 40 (by norm_num) hlog10 x hx1
  have habs : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) by ring]
    exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))])
  have hpow2 : x ^ ((1 : ℝ) / 2) / x ≤ (2 : ℝ)⁻¹ ^ 20 := rpow_div_self_le hx1 (by norm_num) (by norm_num)
  have hpow3 : x ^ ((1 : ℝ) / 3) / x ≤ (2 : ℝ)⁻¹ ^ 26 := rpow_div_self_le hx1 (by norm_num) (by norm_num)
  have hEθ : Eθ x ≤ 2 / 100000 := by
    unfold Eθ
    have hdivpsi : |Chebyshev.psi x - x| / x ≤ 1.93378e-8 := (div_le_iff₀ hxpos).mpr hpsi
    have hcomb : |Chebyshev.theta x - x| / x ≤
        1.93378e-8 + (1 + 1.93378e-8) * (x ^ ((1 : ℝ) / 2) / x) +
          BKLNW.v2.a₂ 40 * (x ^ ((1 : ℝ) / 3) / x) := by
      have h1 := div_le_div_of_nonneg_right (by linarith :
        |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| +
          ((1 + 1.93378e-8) * x ^ ((1 : ℝ) / 2) + BKLNW.v2.a₂ 40 * x ^ ((1 : ℝ) / 3))) hxpos.le
      have h2 : (|Chebyshev.psi x - x| + ((1 + 1.93378e-8) * x ^ ((1 : ℝ) / 2) +
          BKLNW.v2.a₂ 40 * x ^ ((1 : ℝ) / 3))) / x =
          |Chebyshev.psi x - x| / x + (1 + 1.93378e-8) * (x ^ ((1 : ℝ) / 2) / x) +
          BKLNW.v2.a₂ 40 * (x ^ ((1 : ℝ) / 3) / x) := by ring
      linarith
    have hterm2 : (1 + 1.93378e-8 : ℝ) * (x ^ ((1 : ℝ) / 2) / x) ≤ 2 * (2 : ℝ)⁻¹ ^ 20 := by
      nlinarith [div_nonneg (Real.rpow_nonneg hxpos.le ((1 : ℝ) / 2)) hxpos.le]
    have hterm3 : BKLNW.v2.a₂ 40 * (x ^ ((1 : ℝ) / 3) / x) ≤ 120 * (2 : ℝ)⁻¹ ^ 26 :=
      mul_le_mul bklnw_a2_40_le hpow3 (div_nonneg (Real.rpow_nonneg hxpos.le _) hxpos.le) (by norm_num)
    linarith [show (1.93378e-8 : ℝ) + 2 * (2 : ℝ)⁻¹ ^ 20 + 120 * (2 : ℝ)⁻¹ ^ 26 ≤ 2 / 100000 by norm_num]
  have hx149 : 149 ≤ x := by
    have h40 : (149 : ℝ) ≤ Real.exp 40 := by
      rw [show Real.exp 40 = (Real.exp 1) ^ 40 by rw [← Real.exp_nat_mul]; norm_num]
      exact le_trans (show (149 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 40)
    linarith
  exact le_trans hEθ (le_trans mtBound_exp729_ge (mtBound_anti hx149 hx2))

/-! ### Part 5: Regime 4 (`exp 729 ≤ x`), `FKS2.v1.corollary_14` -/

private theorem tail_poly_exp_le {u : ℝ} (hu : 27 ≤ u) :
    1444 * u ^ 5 ≤ Real.exp ((112 / 125 : ℝ) * u) := by
  have hdec := pow_mul_exp_neg_antitone (k := 5) (c := 112 / 125) (a := 27)
    (by norm_num) (by norm_num) (by norm_num) (le_refl (27 : ℝ)) hu hu
  dsimp only at hdec
  have he24 : (271 / 100 : ℝ) ^ 24 ≤ Real.exp ((112 / 125 : ℝ) * 27) := by
    calc (271 / 100 : ℝ) ^ 24
        ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 24
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp ((112 / 125 : ℝ) * 27) := Real.exp_le_exp.mpr (by norm_num)
  have h27 : 1444 * ((27 : ℝ) ^ 5 * Real.exp (-(112 / 125 : ℝ) * 27)) ≤ 1 := by
    rw [show -(112 / 125 : ℝ) * 27 = -((112 / 125 : ℝ) * 27) by ring, Real.exp_neg,
      ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact le_trans (show 1444 * (27 : ℝ) ^ 5 ≤ (271 / 100 : ℝ) ^ 24 by norm_num) he24
  have hmul : 1444 * (u ^ 5 * Real.exp (-(112 / 125 : ℝ) * u)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hdec (by norm_num)) h27
  rw [show -(112 / 125 : ℝ) * u = -((112 / 125 : ℝ) * u) by ring, Real.exp_neg,
    ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hmul
  exact hmul

private theorem regime4 (hfks : FKS2.v1.corollary_14) {x : ℝ} (hx : Real.exp 729 ≤ x) :
    Eθ x ≤ mtBound x := by
  have hx2 : (2 : ℝ) ≤ x :=
    le_trans (le_trans (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_le_exp.mpr (by norm_num))) hx
  refine le_trans (hfks x hx2) ?_
  unfold mtBound admissibleBound
  set R₁ : ℝ := 5.5666305; set L := Real.log x; set u := Real.sqrt L
  have hL : (729 : ℝ) ≤ L := by rw [← Real.log_exp 729]; exact Real.log_le_log (Real.exp_pos 729) hx
  have hu : (27 : ℝ) ≤ u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hupos : 0 < u := by linarith
  have hR1_pos : (0 : ℝ) < R₁ := by unfold R₁; norm_num
  have hRmt_pos : (0 : ℝ) < Rmt := by unfold Rmt; norm_num
  have hsq1 : (L / R₁) ^ ((1 : ℝ) / 2) = u / Real.sqrt R₁ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
  have hpow32 : (L / R₁) ^ ((3 : ℝ) / 2) = u ^ 3 / (R₁ * Real.sqrt R₁) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add (div_pos (by linarith) hR1_pos), Real.rpow_one, hsq1,
      (Real.sq_sqrt (by linarith : 0 ≤ L)).symm]; ring
  have hsq2 : (L / Rmt) ^ ((1 : ℝ) / 2) = u / Real.sqrt Rmt := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
  have hpow14 : (L / Rmt) ^ ((1 : ℝ) / 4) = Real.sqrt u / Real.sqrt (Real.sqrt Rmt) := by
    rw [show ((1 : ℝ) / 4) = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) by norm_num,
      Real.rpow_mul (div_nonneg (by linarith) hRmt_pos.le), hsq2, ← Real.sqrt_eq_rpow, Real.sqrt_div hupos.le]
  rw [hsq1, hpow32, hsq2, hpow14]
  have hR1_lo : (2359 / 1000 : ℝ) ≤ Real.sqrt R₁ := by rw [Real.le_sqrt (by norm_num) hR1_pos.le]; unfold R₁; norm_num
  have hR1_hi : Real.sqrt R₁ ≤ 236 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; unfold R₁; norm_num
  have hR2_lo : (2512 / 1000 : ℝ) ≤ Real.sqrt Rmt := by rw [Real.le_sqrt (by norm_num) hRmt_pos.le]; unfold Rmt; norm_num
  have hR2_hi : Real.sqrt Rmt ≤ 2513 / 1000 := by rw [Real.sqrt_le_left (by norm_num)]; unfold Rmt; norm_num
  have hR2_4_hi : Real.sqrt (Real.sqrt Rmt) ≤ 1586 / 1000 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hcoeff_l : 121.0961 / (R₁ * Real.sqrt R₁) ≤ 923 / 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [show R₁ = 5.5666305 from rfl]
  have hcoeff_r : (244 / 1000 : ℝ) ≤ Amt / Real.sqrt (Real.sqrt Rmt) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [Amt_ge]
  have hexp_diff : (56 / 125 : ℝ) * u ≤ 2 * (u / Real.sqrt R₁) - 1 * (u / Real.sqrt Rmt) := by
    have h1 : (847 / 1000 : ℝ) ≤ 2 / Real.sqrt R₁ := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 / Real.sqrt Rmt ≤ 399 / 1000 := by rw [div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right (show (56 / 125 : ℝ) ≤ 2 / Real.sqrt R₁ - 1 / Real.sqrt Rmt by linarith) hupos.le
    linarith [show (2 / Real.sqrt R₁ - 1 / Real.sqrt Rmt) * u = 2 * (u / Real.sqrt R₁) - 1 * (u / Real.sqrt Rmt) by ring]
  have h38 : 38 * u ^ 3 ≤ Real.sqrt u * Real.exp ((56 / 125 : ℝ) * u) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hupos.le, ← Real.exp_nat_mul]
    calc 38 ^ 2 * (u ^ 3) ^ 2 = u * (1444 * u ^ 5) := by ring
      _ ≤ u * Real.exp ((112 / 125 : ℝ) * u) := mul_le_mul_of_nonneg_left (tail_poly_exp_le hu) hupos.le
      _ = u * Real.exp (↑(2 : ℕ) * ((56 / 125 : ℝ) * u)) := by congr 2; push_cast; ring
  have hmain : (923 / 100 : ℝ) * u ^ 3 * Real.exp (-2 * (u / Real.sqrt R₁)) ≤
      (244 / 1000 : ℝ) * Real.sqrt u * Real.exp (-1 * (u / Real.sqrt Rmt)) := by
    have h2 : (923 / 100 : ℝ) * u ^ 3 ≤ (244 / 1000 : ℝ) * Real.sqrt u * Real.exp ((56 / 125 : ℝ) * u) := by
      calc (923 / 100 : ℝ) * u ^ 3 ≤ (244 / 1000 : ℝ) * (38 * u ^ 3) := by nlinarith [show 0 ≤ u ^ 3 by positivity]
        _ ≤ (244 / 1000 : ℝ) * (Real.sqrt u * Real.exp ((56 / 125 : ℝ) * u)) :=
            mul_le_mul_of_nonneg_left h38 (by norm_num)
        _ = (244 / 1000 : ℝ) * Real.sqrt u * Real.exp ((56 / 125 : ℝ) * u) := by ring
    have h3 : Real.exp ((56 / 125 : ℝ) * u) * Real.exp (-2 * (u / Real.sqrt R₁)) ≤
        Real.exp (-1 * (u / Real.sqrt Rmt)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc (923 / 100 : ℝ) * u ^ 3 * Real.exp (-2 * (u / Real.sqrt R₁))
        ≤ (244 / 1000 : ℝ) * Real.sqrt u * Real.exp ((56 / 125 : ℝ) * u) * Real.exp (-2 * (u / Real.sqrt R₁)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (244 / 1000 : ℝ) * Real.sqrt u * (Real.exp ((56 / 125 : ℝ) * u) * Real.exp (-2 * (u / Real.sqrt R₁))) := by ring
      _ ≤ (244 / 1000 : ℝ) * Real.sqrt u * Real.exp (-1 * (u / Real.sqrt Rmt)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  calc 121.0961 * (u ^ 3 / (R₁ * Real.sqrt R₁)) * Real.exp (-2 * (u / Real.sqrt R₁))
      = (121.0961 / (R₁ * Real.sqrt R₁)) * u ^ 3 * Real.exp (-2 * (u / Real.sqrt R₁)) := by ring
    _ ≤ (923 / 100 : ℝ) * u ^ 3 * Real.exp (-2 * (u / Real.sqrt R₁)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_l (by positivity)) (Real.exp_pos _).le
    _ ≤ (244 / 1000 : ℝ) * Real.sqrt u * Real.exp (-1 * (u / Real.sqrt Rmt)) := hmain
    _ ≤ (Amt / Real.sqrt (Real.sqrt Rmt)) * Real.sqrt u * Real.exp (-1 * (u / Real.sqrt Rmt)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff_r (by positivity)) (Real.exp_pos _).le
    _ = Amt * (Real.sqrt u / Real.sqrt (Real.sqrt Rmt)) * Real.exp (-1 * (u / Real.sqrt Rmt)) := by ring

private theorem challenge_proof
    (hbuthe : Buthe2016.v1.theorem_2_theta) (hrh : PlattTrudgian.v1.rh_up_to)
    (htab : BKLNW.v2.table8_psi_bound_above) (hcor51 : BKLNW.v2.corollary_5_1)
    (hfks : FKS2.v1.corollary_14) : MT.v3.corollary_1 := by
  intro x hx; change Eθ x ≤ mtBound x
  by_cases h1 : x ≤ 599
  · exact regime1 hx h1
  · push Not at h1
    by_cases h2 : x ≤ Real.exp 40
    · exact regime2 hbuthe hrh h1 h2
    · push Not at h2
      by_cases h3 : x ≤ Real.exp 729
      · exact regime3 htab hcor51 h2.le h3
      · push Not at h3; exact regime4 hfks h3.le

end MT.v3.Dev

theorem MT.v3.challenge_corollary_1
    (buthe2016_v1_theorem_2_theta : Buthe2016.v1.theorem_2_theta)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (bklnw_v2_corollary_5_1 : BKLNW.v2.corollary_5_1)
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14) :
    MT.v3.corollary_1 :=
  MT.v3.Dev.challenge_proof buthe2016_v1_theorem_2_theta platttrudgian_v1_rh_up_to
    bklnw_v2_table8_psi_bound_above bklnw_v2_corollary_5_1 fks2_v1_corollary_14
