module

public import Mathlib
public import LeanLab.HelfgottMajor.PV420Split1122

/-!
Route burst S58 round two, burst-20261122, tag pomerance-cases.
Pieces of the two cases of Pomerance 2011 Theorem 1, even and odd χ, along the structure that
Frolenkov arXiv 1107.0381 Sections 3 and 5 follows: Fourier expansion of the interval
indicator, display 12; truncation at a parameter, display 15 and 16; reduction through
Pomerance display 10, Frolenkov display 14, and |τ(χ)| = √q, display 13, to the sum of
|sin| or of |cos mα - cos mβ|, displays 17 and 22; application of Pomerance Lemma 3 or
Section 4; and, for even χ, the doubling S_χ = 2 T_χ of Frolenkov display 1.

Pomerance's own truncation error and choice of H are not quoted by Frolenkov, who uses
Bykovskii smoothing instead, and the Integers PDF is not reachable. So the truncation step
enters below only as a hypothesis `htr`: at Pomerance's H, the truncated expansion with its
error fits the part of the final bound not used by Lemma 3 or Section 4. PROVED here: the even
reduction of intervals to initial segments, the application of Lemma 3 and of Section 4, the
final arithmetic, and the small moduli of the odd case.

AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.PVCases1122

open Real Finset

/-- Frolenkov display 1, the easy half, used by Pomerance for even χ: an interval sum is a
difference of two initial segment sums, so it is at most the sum of their norms. PROVED. -/
theorem interval_le_two_initial {q : ℕ} (χ : DirichletCharacter ℂ q) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      ‖∑ m ∈ range (N + 1), χ (m : ZMod q)‖ + ‖∑ m ∈ range M, χ (m : ZMod q)‖ := by
  by_cases h : M ≤ N + 1
  · have : ∑ m ∈ Icc M N, χ (m : ZMod q) =
        ∑ m ∈ range (N + 1), χ (m : ZMod q) - ∑ m ∈ range M, χ (m : ZMod q) := by
      have hI : Icc M N = Ico M (N + 1) := by ext x; simp
      rw [← Finset.sum_Ico_eq_sub _ h, hI]
    rw [this]; exact norm_sub_le _ _
  · have : Icc M N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, sum_empty, norm_zero]; positivity

/-- Pomerance even case, initial segments: Lemma 3 applied to the truncated sum, then the
final arithmetic, giving T_χ at most half of Pomerance's even bound. PROVED from the
truncation hypothesis `htr` and the hypothesis Lemma 3. -/
theorem even_initial {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hL3 : ∀ (x : ℝ) (n : ℕ), 1 ≤ n → ∑ j ∈ Icc 1 n, |sin (j * x)| / j <
      2 / π * log n + 2 / π * (eulerMascheroniConstant + log 2 + 3 / n))
    (htr : ∃ H : ℕ, 1 ≤ H ∧ ∀ K : ℕ,
      ‖∑ m ∈ range K, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ j ∈ Icc 1 H, |sin (j * (2 * π * K / q))| / j +
        (1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) + 3 / 4 * sqrt q -
          2 / π ^ 2 * sqrt q * (log H + eulerMascheroniConstant + log 2 + 3 / H)))
    (K : ℕ) :
    ‖∑ m ∈ range K, χ (m : ZMod q)‖ ≤
      1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) + 3 / 4 * sqrt q := by
  obtain ⟨H, hH, hK⟩ := htr
  have h1 := hK K
  have h2 := (hL3 (2 * π * K / q) H hH).le
  have hc : 0 ≤ sqrt q / π := div_nonneg (sqrt_nonneg _) pi_pos.le
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have hpi : π ≠ 0 := pi_pos.ne'
  have e : sqrt q / π * (2 / π * log H + 2 / π * (eulerMascheroniConstant + log 2 + 3 / H)) =
      2 / π ^ 2 * sqrt q * (log H + eulerMascheroniConstant + log 2 + 3 / H) := by
    field_simp; ring
  linarith

/-- Pomerance odd case: Section 4 applied to the truncated sum, then the final arithmetic.
PROVED from the truncation hypothesis `htr` and the hypothesis Section 4. -/
theorem odd_from_truncated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hS4 : ∀ (α β : ℝ) (n : ℕ), 1 ≤ n → ∑ m ∈ Icc 1 n, |cos (m * α) - cos (m * β)| / m <
      log n + eulerMascheroniConstant + log 2 + 3 / n)
    (htr : ∃ H : ℕ, 1 ≤ H ∧ ∀ M N : ℕ,
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ m ∈ Icc 1 H,
          |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m +
        (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H)))
    (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  obtain ⟨H, hH, hK⟩ := htr
  have h1 := hK M N
  have h2 := (hS4 (2 * π * M / q) (2 * π * (N + 1) / q) H hH).le
  have hc : 0 ≤ sqrt q / π := div_nonneg (sqrt_nonneg _) pi_pos.le
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- PROVED. Pomerance 2011 Theorem 1, odd case, for the small moduli q below 7 left out of
the truncation step: q = 3, 4, 5, since q = 6 has no primitive character. A finite check of the
interval sums over one period, the largest norm being at most 2 against a bound above 2.08.
Was LEAF class EASY. -/
theorem odd_small {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hq7 : q < 7) (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  have hq3 : 3 ≤ q := by
    have hp := NeZero.pos q
    by_contra! hh
    have he : q = 2 := by omega
    subst q
    apply hodd
    convert map_one χ using 2 <;> decide
  have ho : χ.Odd := χ.even_or_odd.resolve_left hodd
  have hlog : 1 ≤ log (q : ℝ) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hq3)
  have hbudget : sqrt (q : ℝ) ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
    have hl : 0 ≤ log (log (q : ℝ)) := Real.log_nonneg hlog
    have h : 0 ≤ 1 / (2 * π) * sqrt q * log q := by positivity
    have h' : 0 ≤ 1 / π * sqrt q * log (log q) := by positivity
    linarith
  have reduce (C : ℝ) (hC : 0 ≤ C)
      (hfull : (∑ n ∈ range q, χ (n : ZMod q)) = 0)
      (hfinite : ∀ r s : ℕ, r < q → s < q →
        ‖(∑ n ∈ range r, χ (n : ZMod q)) - ∑ n ∈ range s, χ (n : ZMod q)‖ ≤ C) :
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤ C := by
    let S : ℕ → ℂ := fun n => ∑ j ∈ range n, χ (j : ZMod q)
    have hp : Function.Periodic S q := by
      intro n
      induction n with
      | zero => simpa [S] using hfull
      | succ n ih =>
        change (∑ j ∈ range (n + q), χ (j : ZMod q)) =
          ∑ j ∈ range n, χ (j : ZMod q) at ih
        rw [show n + 1 + q = n + q + 1 by omega]
        simp only [S, sum_range_succ]
        rw [ih]
        simp
    by_cases hMN : M ≤ N + 1
    · have he : Icc M N = Ico M (N + 1) := by ext x; simp
      rw [he, sum_Ico_eq_sub _ hMN]
      change ‖S (N + 1) - S M‖ ≤ C
      rw [← hp.map_mod_nat (N + 1), ← hp.map_mod_nat M]
      exact hfinite _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]
      exact hC
  have hsmall : ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      if q = 3 then 1 else 2 := by
    interval_cases q
    · have h0 : χ (0 : ZMod 3) = 0 := χ.map_nonunit (by decide)
      have h2 : χ (2 : ZMod 3) = -1 := by
        rw [show (2 : ZMod 3) = -1 by decide]
        exact ho
      apply reduce 1 (by norm_num) (by norm_num [sum_range_succ, h0, h2])
      intro r s hr hs
      interval_cases r <;> interval_cases s <;> norm_num [sum_range_succ, h0, h2]
    · have h0 : χ (0 : ZMod 4) = 0 := χ.map_nonunit (by decide)
      have h2 : χ (2 : ZMod 4) = 0 := χ.map_nonunit (by decide)
      have h3 : χ (3 : ZMod 4) = -1 := by
        rw [show (3 : ZMod 4) = -1 by decide]
        exact ho
      apply reduce 2 (by norm_num) (by norm_num [sum_range_succ, h0, h2, h3])
      intro r s hr hs
      interval_cases r <;> interval_cases s <;> norm_num [sum_range_succ, h0, h2, h3]
    · have h0 : χ (0 : ZMod 5) = 0 := χ.map_nonunit (by decide)
      have h3 : χ (3 : ZMod 5) = -χ 2 := by
        rw [show (3 : ZMod 5) = -(2 : ZMod 5) by decide]
        exact DirichletCharacter.Odd.eval_neg χ 2 ho
      have h4 : χ (4 : ZMod 5) = -1 := by
        rw [show (4 : ZMod 5) = -1 by decide]
        exact ho
      apply reduce 2 (by norm_num) (by norm_num [sum_range_succ, h0, h3, h4])
      intro r s hr hs
      have hu := χ.norm_le_one (2 : ZMod 5)
      have hu1 : ‖1 + χ (2 : ZMod 5)‖ ≤ 2 := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖χ (2 : ZMod 5)‖ := norm_add_le _ _
             _ ≤ 2 := by norm_num; linarith
      have hum : ‖-χ (2 : ZMod 5) + -1‖ ≤ 2 := by
        rw [show -χ (2 : ZMod 5) + -1 = -(1 + χ (2 : ZMod 5)) by ring, norm_neg]
        exact hu1
      interval_cases r <;> interval_cases s <;>
        norm_num [sum_range_succ, h3, h4, h0] <;> linarith
    · have h0 : χ (0 : ZMod 6) = 0 := χ.map_nonunit (by decide)
      have h2 : χ (2 : ZMod 6) = 0 := χ.map_nonunit (by decide)
      have h3 : χ (3 : ZMod 6) = 0 := χ.map_nonunit (by decide)
      have h4 : χ (4 : ZMod 6) = 0 := χ.map_nonunit (by decide)
      have h5 : χ (5 : ZMod 6) = -1 := by
        rw [show (5 : ZMod 6) = -1 by decide]
        exact ho
      apply reduce 2 (by norm_num) (by norm_num [sum_range_succ, h0, h2, h3, h4, h5])
      intro r s hr hs
      interval_cases r <;> interval_cases s <;> norm_num [sum_range_succ, h0, h2, h3, h4, h5]
  apply hsmall.trans
  apply le_trans _ hbudget
  split_ifs with hh
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ q))
  · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (by omega : 4 ≤ q))

end LeanLab.HelfgottMajor.PVCases1122

