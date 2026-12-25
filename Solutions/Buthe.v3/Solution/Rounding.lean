/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Arithmetic
import Solution.Stirling
import Mathlib.NumberTheory.Chebyshev

namespace Arithmetic

variable {N B R c e up un p h ap an : ℕ}

/-- Only the positive log weights incur upper rounding errors. -/
private theorem ro_term (N B c e up un k : ℕ) (a : ℝ) (hb : 1 ≤ B) (hm : B ≤ N/k)
    (hfac : FactorialCert.G (N/k : ℕ) + a ≤ Real.log ((N/k).factorial : ℝ) ∧
      Real.log ((N/k).factorial : ℝ) ≤ FactorialCert.G (N/k : ℕ) + a + 1/(4*((N/k : ℕ) : ℝ)))
    (hlm : (ilog (N/k) : ℝ) / scale ≤ Real.log (N/k : ℕ) ∧
      Real.log (N/k : ℕ) ≤ (ilog (N/k) : ℝ) / scale + 1/(10:ℝ)^9)
    (hlk : (ilog k : ℝ) / scale ≤ Real.log k ∧
      Real.log k ≤ (ilog k : ℝ) / scale + 1/(10:ℝ)^9) :
    (((bit c k : ℝ) - bit e k) * Real.log ((N/k).factorial : ℝ) -
      ((dig up k : ℝ) - dig un k)*Real.log k) ≤
      ((val N c e un k : ℝ) - val N e c up k)/(2*scale) + ((bit c k : ℝ) - bit e k)*a +
      (weight N c un k : ℝ)/(2*10^9) + 1/(4*(B:ℝ)) := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B from hb)
  have hM : (B : ℝ) ≤ (↑(N/k : ℕ) : ℝ) := by exact_mod_cast hm
  have herr : (bit c k : ℝ) * (1/(4*((N/k : ℕ) : ℝ))) ≤ 1/(4*(B:ℝ)) := by
    calc
      _ ≤ 1/(4*((N/k : ℕ) : ℝ)) := mul_le_of_le_one_left (by positivity)
        (by exact_mod_cast bit_le_one c k)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold FactorialCert.G at hfac
  unfold val weight
  unfold scale at hlm hlk ⊢
  push_cast at hlm hlk ⊢
  have hc := mul_le_mul_of_nonneg_left hfac.2 (Nat.cast_nonneg (α := ℝ) (bit c k))
  have he := mul_le_mul_of_nonneg_left hfac.1 (Nat.cast_nonneg (α := ℝ) (bit e k))
  have hmc := mul_le_mul_of_nonneg_left hlm.2
    (show 0 ≤ (bit c k : ℝ) * (↑(N/k : ℕ) + 1/2) by positivity)
  have hme := mul_le_mul_of_nonneg_left hlm.1
    (show 0 ≤ (bit e k : ℝ) * (↑(N/k : ℕ) + 1/2) by positivity)
  have hn := mul_le_mul_of_nonneg_left hlk.2 (Nat.cast_nonneg (α := ℝ) (dig un k))
  have hp := mul_le_mul_of_nonneg_left hlk.1 (Nat.cast_nonneg (α := ℝ) (dig up k))
  linarith only [hc, he, hmc, hme, hn, hp, herr]

private lemma ro_sum (f : ℕ → ℕ) (b : ℕ) :
    ∑ k ∈ Finset.Icc 1 b, (f k : ℝ) = (foldSum f 0 b : ℝ) := by
  induction b with
  | zero => simp [foldSum]
  | succ b ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos b), ih, foldSum, Nat.zero_add,
      Nat.cast_add, add_comm]

/-- Sum the signed main terms, common constant, log-rounding errors and factorial remainders. -/
private theorem Valid.ro_total (cert : Valid N B R c e up un p h ap an)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (∑ k ∈ Finset.Icc 1 B, (((val N c e un k : ℝ) - val N e c up k)/(2*scale) +
      ((bit c k : ℝ) - bit e k)*a + (weight N c un k : ℝ)/(2*10^9) + 1/(4*(B:ℝ)))) ≤
    ((ap : ℝ) - an)/(2*scale) + 9 := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B from cert.bounds.1)
  have hrem : (B : ℝ) * 1 / (4*(B:ℝ)) = 1/4 := by field_simp
  have hconst : (foldSum (bit c) 0 B : ℝ) ≤ foldSum (bit e) 0 B + 8 := by
    exact_mod_cast cert.constant
  have ha' : ((foldSum (bit c) 0 B : ℝ) - foldSum (bit e) 0 B)*a ≤ 8 := by
    calc
      _ ≤ 8 * a := mul_le_mul_of_nonneg_right (by linarith only [hconst]) ha.1
      _ ≤ 8 := by linarith only [ha.2]
  have hw : (foldSum (weight N c un) 0 B : ℝ) ≤ 10^9 := by exact_mod_cast cert.err
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ro_sum, cert.valp, cert.valn, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hrem]
  linarith only [ha', hw]

private theorem Valid.ro_finish (cert : Valid N B R c e up un p h ap an) (hN : 1 ≤ N)
    {x : ℝ} (hx : x ≤ ((ap : ℝ) - an)/(2*scale) + 9) :
    1.8 ≤ ((N : ℝ) - x) / Real.sqrt N := by
  obtain ⟨hle, hsq⟩ := cert.finish
  have hs : 0 < (2 : ℝ) * scale := by norm_num [scale]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hsq
  push_cast [Nat.cast_sub hle] at hcast
  have hroot : 9 * Real.sqrt N * (2 * scale) ≤
      5 * ((an : ℝ) + 2 * scale * N - (ap + 2 * scale * 9)) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hle)))
    rw [mul_pow, mul_pow, Real.sq_sqrt hn.le, mul_pow (5 : ℝ)]
    norm_num
    exact hcast
  rw [le_div_iff₀ (Real.sqrt_pos.2 hn), le_sub_comm]
  apply hx.trans
  rw [← le_sub_iff_add_le, div_le_iff₀ hs]
  linarith only [hroot]

/-- Convert the certified integer sums and the logarithm enclosure to a theta bound. -/
theorem Valid.theta_bound (cert : Valid N B R c e up un p h ap an)
    (ht : Chebyshev.theta N ≤ ∑ k ∈ Finset.Icc 1 B,
      (((bit c k : ℝ) - bit e k) * Real.log ((N/k).factorial : ℝ) -
        ((dig up k : ℝ) - dig un k)*Real.log k))
    (hlog : ∀ (n : ℕ), 1 ≤ n → n < 2^26 →
      (ilog n : ℝ) / scale ≤ Real.log n ∧ Real.log n ≤ (ilog n : ℝ) / scale + 1/(10:ℝ)^9) :
    1.8 ≤ ((N:ℝ) - Chebyshev.theta N) / Real.sqrt N := by
  obtain ⟨hb, hsq, _, _, hlim, _⟩ := cert.bounds
  have hBN : B ≤ N := (Nat.le_mul_of_pos_right B hb).trans hsq
  have hN := hb.trans hBN
  obtain ⟨a, ha, hfac⟩ := FactorialCert.error N hN
  apply cert.ro_finish hN
  refine ht.trans (le_trans (Finset.sum_le_sum ?_) (cert.ro_total ha))
  intro k hk
  obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
  have hm : B ≤ N/k := (Nat.le_div_iff_mul_le hk1).mpr ((Nat.mul_le_mul_left B hkB).trans hsq)
  have hmN := Nat.div_le_self N k
  exact ro_term N B c e up un k a hb hm (hfac _ (hb.trans hm) hmN)
    (hlog _ (hb.trans hm) (hmN.trans_lt hlim)) (hlog _ hk1 ((hkB.trans hBN).trans_lt hlim))

end Arithmetic
